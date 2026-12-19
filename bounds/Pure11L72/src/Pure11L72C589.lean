import Pure11L72C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000

namespace Pure11L72
open LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge
open LeapsInBounds.Golomb
def t225188 : CertTree := (.conflictDup 2 5 6 10)
theorem t225188_ok : checkTreeNode 11 72 15 [3,5,14,1,9,12,7,11,2,4] [] [] t225188 = true := by
  decide +kernel
def t225187 : CertTree := (.dual 7 [(1,p 0x2c418820c2)] [])
theorem t225187_ok : checkTreeNode 11 72 15 [3,5,0,1,9,12,7,11,2,4] [14] [] t225187 = true := by
  decide +kernel
def t218824 : CertTree := (.conflictDup 3 6 7 9)
theorem t218824_ok : checkTreeNode 11 72 14 [3,8,0,1,9,5,7,13,2,4] [] [] t218824 = true := by
  decide +kernel
def t218823 : CertTree := (.conflictDup 1 3 4 7)
theorem t218823_ok : checkTreeNode 11 72 14 [3,8,13,1,9,5,7,0,2,4] [] [] t218823 = true := by
  decide +kernel
def t218822 : CertTree := (.dual 30 [(1,p 0xa94838a418420a34518828c2),(2,p 0x54a41c420c2c418820c2),(2,p 0x52101c318818c2)] [])
theorem t218822_ok : checkTreeNode 11 72 14 [3,8,0,1,9,5,7,0,2,4] [13] [] t218822 = true := by
  decide +kernel
def t218821 : CertTree := (.conflictDup 0 3 6 8)
theorem t218821_ok : checkTreeNode 11 72 14 [3,8,9,1,0,5,7,13,2,4] [] [] t218821 = true := by
  decide +kernel
def t218820 : CertTree := (.conflictDup 1 4 4 6)
theorem t218820_ok : checkTreeNode 11 72 14 [3,8,9,1,13,5,7,0,2,4] [] [] t218820 = true := by
  decide +kernel
def t218819 : CertTree := (.dual 30 [(1,p 0x1529071483111ca40c51852882942),(2,p 0x54a41c420c3c62902946),(2,p 0x29081a2948),(1,p 0x294a)] [])
theorem t218819_ok : checkTreeNode 11 72 14 [3,8,9,1,0,5,7,0,2,4] [13] [] t218819 = true := by
  decide +kernel
def t218818 : CertTree := (.branch false t225187 [(2,t225188)])
theorem t218818_ok : checkTreeNode 11 72 14 [3,5,0,1,9,12,7,11,2,4] [] [] t218818 = true := by
  dsimp only [t218818, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t225187_ok,t225188_ok]
  decide +kernel
def t218817 : CertTree := (.conflictDup 0 3 7 10)
theorem t218817_ok : checkTreeNode 11 72 14 [3,5,11,1,9,0,7,13,2,4] [] [] t218817 = true := by
  decide +kernel
def t218816 : CertTree := (.conflictDup 0 4 5 7)
theorem t218816_ok : checkTreeNode 11 72 14 [3,5,11,1,9,13,7,0,2,4] [] [] t218816 = true := by
  decide +kernel
def t218815 : CertTree := (.dual 30 [(1,p 0x54a41ca9062873103186),(2,p 0x2a520e4473143188),(2,p 0x29081e318a),(1,p 0x318c)] [])
theorem t218815_ok : checkTreeNode 11 72 14 [3,5,11,1,9,0,7,0,2,4] [13] [] t218815 = true := by
  decide +kernel
def t204859 : CertTree := (.conflictDup 3 5 7 10)
theorem t204859_ok : checkTreeNode 11 72 13 [3,8,0,1,12,5,10,7,2,4] [] [] t204859 = true := by
  decide +kernel
def t204858 : CertTree := (.conflictDup 2 4 7 10)
theorem t204858_ok : checkTreeNode 11 72 13 [3,8,12,1,0,5,10,7,2,4] [] [] t204858 = true := by
  decide +kernel
def t204857 : CertTree := (.dual 30 [(1,p 0x22394834518828c2),(2,p 0x1e31482c418820c2),(2,p 0x1a29481c318818c2),(1,p 0x294a)] [])
theorem t204857_ok : checkTreeNode 11 72 13 [3,8,0,1,0,5,10,7,2,4] [12] [] t204857 = true := by
  decide +kernel
def t204856 : CertTree := (.branch false t218822 [(2,t218823),(7,t218824)])
theorem t204856_ok : checkTreeNode 11 72 13 [3,8,0,1,9,5,7,0,2,4] [] [] t204856 = true := by
  dsimp only [t204856, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t218822_ok,t218823_ok,t218824_ok]
  decide +kernel
def t204855 : CertTree := (.branch false t218819 [(4,t218820),(7,t218821)])
theorem t204855_ok : checkTreeNode 11 72 13 [3,8,9,1,0,5,7,0,2,4] [] [] t204855 = true := by
  dsimp only [t204855, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t218819_ok,t218820_ok,t218821_ok]
  decide +kernel
def t204854 : CertTree := (.conflictDup 0 4 6 8)
theorem t204854_ok : checkTreeNode 11 72 13 [3,10,7,1,0,5,12,9,2,4] [] [] t204854 = true := by
  decide +kernel
def t204853 : CertTree := (.conflictDup 1 3 4 6)
theorem t204853_ok : checkTreeNode 11 72 13 [3,10,7,1,12,5,0,9,2,4] [] [] t204853 = true := by
  decide +kernel
def t204852 : CertTree := (.dual 30 [(1,p 0xa9473111ca40c51852882942),(2,p 0x2a41cc3c62902946),(2,p 0xf1ce61a2948),(1,p 0x739c294a)] [])
theorem t204852_ok : checkTreeNode 11 72 13 [3,10,7,1,0,5,0,9,2,4] [12] [] t204852 = true := by
  decide +kernel
def t204851 : CertTree := (.conflictDup 3 6 7 9)
theorem t204851_ok : checkTreeNode 11 72 13 [3,7,0,1,8,5,11,12,2,4] [] [] t204851 = true := by
  decide +kernel
def t204850 : CertTree := (.conflictDup 2 4 4 6)
theorem t204850_ok : checkTreeNode 11 72 13 [3,7,12,1,8,5,11,0,2,4] [] [] t204850 = true := by
  decide +kernel
def t204849 : CertTree := (.dual 30 [(1,p 0xa94838a418420a34518828c2),(2,p 0x54a41c420c2c418820c2),(2,p 0x52101c318818c2)] [])
theorem t204849_ok : checkTreeNode 11 72 13 [3,7,0,1,8,5,11,0,2,4] [12] [] t204849 = true := by
  decide +kernel
def t204848 : CertTree := (.conflictDup 3 5 7 10)
theorem t204848_ok : checkTreeNode 11 72 13 [3,5,0,1,12,11,10,7,2,4] [] [] t204848 = true := by
  decide +kernel
def t204847 : CertTree := (.conflictDup 2 4 7 10)
theorem t204847_ok : checkTreeNode 11 72 13 [3,5,12,1,0,11,10,7,2,4] [] [] t204847 = true := by
  decide +kernel
def t204846 : CertTree := (.dual 30 [(1,p 0x22394834518828c2),(2,p 0x1e31482c418820c2),(2,p 0x1a29481c318818c2),(1,p 0x294a)] [])
theorem t204846_ok : checkTreeNode 11 72 13 [3,5,0,1,0,11,10,7,2,4] [12] [] t204846 = true := by
  decide +kernel
def t204845 : CertTree := (.conflictDup 3 5 7 10)
theorem t204845_ok : checkTreeNode 11 72 13 [3,5,0,1,12,10,11,7,2,4] [] [] t204845 = true := by
  decide +kernel
def t204844 : CertTree := (.conflictDup 2 4 7 10)
theorem t204844_ok : checkTreeNode 11 72 13 [3,5,12,1,0,10,11,7,2,4] [] [] t204844 = true := by
  decide +kernel
def t204843 : CertTree := (.dual 30 [(1,p 0x22394834518828c2),(2,p 0x1e31482c418820c2),(2,p 0x1a29481c318818c2),(1,p 0x294a)] [])
theorem t204843_ok : checkTreeNode 11 72 13 [3,5,0,1,0,10,11,7,2,4] [12] [] t204843 = true := by
  decide +kernel
def t204842 : CertTree := (.conflictDup 4 6 6 10)
theorem t204842_ok : checkTreeNode 11 72 13 [3,5,0,1,12,10,7,9,2,4] [] [] t204842 = true := by
  decide +kernel
def t204841 : CertTree := (.conflictDup 1 4 6 9)
theorem t204841_ok : checkTreeNode 11 72 13 [3,5,12,1,0,10,7,9,2,4] [] [] t204841 = true := by
  decide +kernel
def t204840 : CertTree := (.dual 30 [(1,p 0x22394834518828c2),(2,p 0x1e31482c418820c2),(2,p 0x1a29481c318818c2),(1,p 0x294a)] [])
theorem t204840_ok : checkTreeNode 11 72 13 [3,5,0,1,0,10,7,9,2,4] [12] [] t204840 = true := by
  decide +kernel
def t204839 : CertTree := (.conflictDup 4 6 6 8)
theorem t204839_ok : checkTreeNode 11 72 13 [3,5,0,1,10,9,7,12,2,4] [] [] t204839 = true := by
  decide +kernel
def t204838 : CertTree := (.conflictDup 0 3 3 6)
theorem t204838_ok : checkTreeNode 11 72 13 [3,5,12,1,10,9,7,0,2,4] [] [] t204838 = true := by
  decide +kernel
def t204837 : CertTree := (.dual 8 [(1,p 0x54a41c4a0c2c418820c2)] [])
theorem t204837_ok : checkTreeNode 11 72 13 [3,5,0,1,10,9,7,0,2,4] [12] [] t204837 = true := by
  decide +kernel
def t204836 : CertTree := (.advance 7 9 t218818)
theorem t204836_ok : checkTreeNode 11 72 13 [3,5,0,1,9,12,7,11,2,4] [] [] t204836 = true := by
  dsimp only [t204836, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t218818_ok]
  decide +kernel
def t204835 : CertTree := (.conflictDup 1 3 7 10)
theorem t204835_ok : checkTreeNode 11 72 13 [3,5,12,1,9,0,7,11,2,4] [] [] t204835 = true := by
  decide +kernel
def t204834 : CertTree := (.dual 9 [(1,p 0x44731431882c518828c2)] [])
theorem t204834_ok : checkTreeNode 11 72 13 [3,5,0,1,9,0,7,11,2,4] [12] [] t204834 = true := by
  decide +kernel
def t204833 : CertTree := (.conflictDup 5 7 7 10)
theorem t204833_ok : checkTreeNode 11 72 13 [3,5,0,1,9,11,7,12,2,4] [] [] t204833 = true := by
  decide +kernel
def t204832 : CertTree := (.conflictDup 1 4 5 7)
theorem t204832_ok : checkTreeNode 11 72 13 [3,5,12,1,9,11,7,0,2,4] [] [] t204832 = true := by
  decide +kernel
def t204831 : CertTree := (.dual 10002 [(833,p 0x2a520e2c418820c2),(834,p 0x2a520e2c318818c2)] [])
theorem t204831_ok : checkTreeNode 11 72 13 [3,5,0,1,9,11,7,0,2,4] [12] [] t204831 = true := by
  decide +kernel
def t204830 : CertTree := (.branch false t218815 [(5,t218816),(7,t218817)])
theorem t204830_ok : checkTreeNode 11 72 13 [3,5,11,1,9,0,7,0,2,4] [] [] t204830 = true := by
  dsimp only [t204830, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t218815_ok,t218816_ok,t218817_ok]
  decide +kernel
def t204829 : CertTree := (.conflictDup 4 6 6 8)
theorem t204829_ok : checkTreeNode 11 72 13 [3,5,0,1,12,7,10,9,2,4] [] [] t204829 = true := by
  decide +kernel
def t204828 : CertTree := (.conflictDup 0 4 6 9)
theorem t204828_ok : checkTreeNode 11 72 13 [3,5,12,1,0,7,10,9,2,4] [] [] t204828 = true := by
  decide +kernel
def t204827 : CertTree := (.dual 10004 [(78,p 0x26494834618828c2),(310,p 0x1e31482c418820c2),(930,p 0x1a31482c418820c2),(232,p 0x34629020c6),(698,p 0x162948)] [])
theorem t204827_ok : checkTreeNode 11 72 13 [3,5,0,1,0,7,10,9,2,4] [12] [] t204827 = true := by
  decide +kernel
def t204826 : CertTree := (.conflictDup 3 6 7 10)
theorem t204826_ok : checkTreeNode 11 72 13 [3,5,0,1,10,7,9,12,2,4] [] [] t204826 = true := by
  decide +kernel
def t204825 : CertTree := (.conflictDup 1 3 4 6)
theorem t204825_ok : checkTreeNode 11 72 13 [3,5,12,1,10,7,9,0,2,4] [] [] t204825 = true := by
  decide +kernel
def t204824 : CertTree := (.dual 11 [(1,p 0xa94838a418420a34618828c2),(1,p 0x4210)] [])
theorem t204824_ok : checkTreeNode 11 72 13 [3,5,0,1,10,7,9,0,2,4] [12] [] t204824 = true := by
  decide +kernel
def t204823 : CertTree := (.conflictDup 5 7 7 10)
theorem t204823_ok : checkTreeNode 11 72 13 [3,5,0,1,9,7,11,12,2,4] [] [] t204823 = true := by
  decide +kernel
def t204822 : CertTree := (.conflictDup 1 4 5 7)
theorem t204822_ok : checkTreeNode 11 72 13 [3,5,12,1,9,7,11,0,2,4] [] [] t204822 = true := by
  decide +kernel
def t204821 : CertTree := (.dual 11 [(1,p 0xa94838a418420a34618828c2),(1,p 0x4210)] [])
theorem t204821_ok : checkTreeNode 11 72 13 [3,5,0,1,9,7,11,0,2,4] [12] [] t204821 = true := by
  decide +kernel
def t179665 : CertTree := (.branch false t204857 [(2,t204858),(4,t204859)])
theorem t179665_ok : checkTreeNode 11 72 12 [3,8,0,1,0,5,10,7,2,4] [] [] t179665 = true := by
  dsimp only [t179665, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t204857_ok,t204858_ok,t204859_ok]
  decide +kernel
def t179664 : CertTree := (.conflictDup 0 2 7 9)
theorem t179664_ok : checkTreeNode 11 72 12 [3,10,8,1,0,5,7,11,2,4] [] [] t179664 = true := by
  decide +kernel
def t179663 : CertTree := (.conflictDup 3 5 5 7)
theorem t179663_ok : checkTreeNode 11 72 12 [3,10,8,1,11,5,7,0,2,4] [] [] t179663 = true := by
  decide +kernel
def t179662 : CertTree := (.dual 30 [(1,p 0x1529071483111ca40c51852882942),(2,p 0x54a41c420c3c62902946),(2,p 0x29081a2948),(1,p 0x294a)] [])
theorem t179662_ok : checkTreeNode 11 72 12 [3,10,8,1,0,5,7,0,2,4] [11] [] t179662 = true := by
  decide +kernel
def t179661 : CertTree := (.advance 5 7 t204856)
theorem t179661_ok : checkTreeNode 11 72 12 [3,8,0,1,9,5,7,0,2,4] [] [] t179661 = true := by
  dsimp only [t179661, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t204856_ok]
  decide +kernel
def t179660 : CertTree := (.advance 5 7 t204855)
theorem t179660_ok : checkTreeNode 11 72 12 [3,8,9,1,0,5,7,0,2,4] [] [] t179660 = true := by
  dsimp only [t179660, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t204855_ok]
  decide +kernel
def t179659 : CertTree := (.branch false t204852 [(4,t204853),(6,t204854)])
theorem t179659_ok : checkTreeNode 11 72 12 [3,10,7,1,0,5,0,9,2,4] [] [] t179659 = true := by
  dsimp only [t179659, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t204852_ok,t204853_ok,t204854_ok]
  decide +kernel
def t179658 : CertTree := (.conflictDup 1 3 7 10)
theorem t179658_ok : checkTreeNode 11 72 12 [3,10,7,1,0,5,9,11,2,4] [] [] t179658 = true := by
  decide +kernel
def t179657 : CertTree := (.conflictDup 1 3 3 6)
theorem t179657_ok : checkTreeNode 11 72 12 [3,10,7,1,11,5,9,0,2,4] [] [] t179657 = true := by
  decide +kernel
def t179656 : CertTree := (.dual 30 [(1,p 0x1529071483111ca40c51852882942),(2,p 0x54a41c420c3c62902946),(2,p 0x29081a2948),(1,p 0x294a)] [])
theorem t179656_ok : checkTreeNode 11 72 12 [3,10,7,1,0,5,9,0,2,4] [11] [] t179656 = true := by
  decide +kernel
def t179655 : CertTree := (.conflictDup 1 4 7 10)
theorem t179655_ok : checkTreeNode 11 72 12 [3,9,7,1,0,5,10,11,2,4] [] [] t179655 = true := by
  decide +kernel
def t179654 : CertTree := (.conflictDup 1 3 4 6)
theorem t179654_ok : checkTreeNode 11 72 12 [3,9,7,1,11,5,10,0,2,4] [] [] t179654 = true := by
  decide +kernel
def t179653 : CertTree := (.dual 30 [(1,p 0x1529071483111ca40c51852882942),(2,p 0x54a41c420c3c62902946),(2,p 0x29081a2948),(1,p 0x294a)] [])
theorem t179653_ok : checkTreeNode 11 72 12 [3,9,7,1,0,5,10,0,2,4] [11] [] t179653 = true := by
  decide +kernel
def t179652 : CertTree := (.conflictDup 4 6 7 9)
theorem t179652_ok : checkTreeNode 11 72 12 [3,7,0,1,8,5,0,11,2,4] [] [] t179652 = true := by
  decide +kernel
def t179651 : CertTree := (.branch false t204849 [(2,t204850),(7,t204851)])
theorem t179651_ok : checkTreeNode 11 72 12 [3,7,0,1,8,5,11,0,2,4] [] [] t179651 = true := by
  dsimp only [t179651, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t204849_ok,t204850_ok,t204851_ok]
  decide +kernel
def t179650 : CertTree := (.dual 9999 [(3333,p 0xa9e39cc)] [])
theorem t179650_ok : checkTreeNode 11 72 12 [3,7,11,1,8,5,0,0,2,4] [] [] t179650 = true := by
  decide +kernel
def t179649 : CertTree := (.dual 30 [(1,p 0x2aa94730839439c834518828c2),(2,p 0x1554839839ca2c418820c2),(2,p 0xa9e39cc1c318818c2),(1,p 0x39ce)] [])
theorem t179649_ok : checkTreeNode 11 72 12 [3,7,0,1,8,5,0,0,2,4] [11] [] t179649 = true := by
  decide +kernel
def t179648 : CertTree := (.dual 2 [(1,p 0xf1ce6162948)] [])
theorem t179648_ok : checkTreeNode 11 72 12 [3,7,8,1,0,5,0,11,2,4] [] [] t179648 = true := by
  decide +kernel
def t179647 : CertTree := (.conflictDup 1 4 5 7)
theorem t179647_ok : checkTreeNode 11 72 12 [3,7,8,1,0,5,11,0,2,4] [] [] t179647 = true := by
  decide +kernel
def t179646 : CertTree := (.conflictDup 1 4 4 6)
theorem t179646_ok : checkTreeNode 11 72 12 [3,7,8,1,11,5,0,0,2,4] [] [] t179646 = true := by
  decide +kernel
def t179645 : CertTree := (.dual 30 [(1,p 0x2aa9473111ca40c51852882942),(2,p 0xaaa41cc3c62902946),(2,p 0x54f1ce61a2948),(1,p 0x739c294a)] [])
theorem t179645_ok : checkTreeNode 11 72 12 [3,7,8,1,0,5,0,0,2,4] [11] [] t179645 = true := by
  decide +kernel
def t179644 : CertTree := (.branch false t204846 [(2,t204847),(4,t204848)])
theorem t179644_ok : checkTreeNode 11 72 12 [3,5,0,1,0,11,10,7,2,4] [] [] t179644 = true := by
  dsimp only [t179644, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t204846_ok,t204847_ok,t204848_ok]
  decide +kernel
def t179643 : CertTree := (.dual 2 [(1,p 0x631820c6),(1,p 0x318c)] [])
theorem t179643_ok : checkTreeNode 11 72 12 [3,5,0,1,11,0,10,7,2,4] [] [] t179643 = true := by
  decide +kernel
def t179642 : CertTree := (.conflictDup 0 3 6 9)
theorem t179642_ok : checkTreeNode 11 72 12 [3,5,11,1,0,0,10,7,2,4] [] [] t179642 = true := by
  decide +kernel
def t179641 : CertTree := (.dual 30 [(1,p 0xaa2394834518828c2),(2,p 0x89e31482c418820c2),(2,p 0x79a29481c318818c2),(1,p 0x1a294a)] [])
theorem t179641_ok : checkTreeNode 11 72 12 [3,5,0,1,0,0,10,7,2,4] [11] [] t179641 = true := by
  decide +kernel
def t179640 : CertTree := (.branch false t204843 [(2,t204844),(4,t204845)])
theorem t179640_ok : checkTreeNode 11 72 12 [3,5,0,1,0,10,11,7,2,4] [] [] t179640 = true := by
  dsimp only [t179640, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t204843_ok,t204844_ok,t204845_ok]
  decide +kernel
def t179639 : CertTree := (.dual 2 [(1,p 0x739c20c6),(1,p 0x39ce)] [])
theorem t179639_ok : checkTreeNode 11 72 12 [3,5,0,1,11,10,0,7,2,4] [] [] t179639 = true := by
  decide +kernel
def t179638 : CertTree := (.dual 4 [(1,p 0x111ce6162948),(1,p 0x1ce7162948)] [])
theorem t179638_ok : checkTreeNode 11 72 12 [3,5,11,1,0,10,0,7,2,4] [] [] t179638 = true := by
  decide +kernel
def t179637 : CertTree := (.dual 10004 [(78,p 0x1528e626494834618828c2),(310,p 0x1524e61e31482c418820c2),(620,p 0x1524e61a31482c418820c2),(310,p 0x1520e61a31482c418820c2),(232,p 0x39ce34629020c6),(698,p 0x162948)] [])
theorem t179637_ok : checkTreeNode 11 72 12 [3,5,0,1,0,10,0,7,2,4] [11] [] t179637 = true := by
  decide +kernel
def t179636 : CertTree := (.branch false t204840 [(2,t204841),(4,t204842)])
theorem t179636_ok : checkTreeNode 11 72 12 [3,5,0,1,0,10,7,9,2,4] [] [] t179636 = true := by
  dsimp only [t179636, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t204840_ok,t204841_ok,t204842_ok]
  decide +kernel
def t179635 : CertTree := (.branch false t204837 [(2,t204838),(7,t204839)])
theorem t179635_ok : checkTreeNode 11 72 12 [3,5,0,1,10,9,7,0,2,4] [] [] t179635 = true := by
  dsimp only [t179635, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t204837_ok,t204838_ok,t204839_ok]
  decide +kernel
def t179634 : CertTree := (.branch false t204834 [(2,t204835),(5,t204836)])
theorem t179634_ok : checkTreeNode 11 72 12 [3,5,0,1,9,0,7,11,2,4] [] [] t179634 = true := by
  dsimp only [t179634, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t204834_ok,t204835_ok,t204836_ok]
  decide +kernel
def t179633 : CertTree := (.branch false t204831 [(2,t204832),(7,t204833)])
theorem t179633_ok : checkTreeNode 11 72 12 [3,5,0,1,9,11,7,0,2,4] [] [] t179633 = true := by
  dsimp only [t179633, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t204831_ok,t204832_ok,t204833_ok]
  decide +kernel
def t179632 : CertTree := (.advance 2 4 t204830)
theorem t179632_ok : checkTreeNode 11 72 12 [3,5,11,1,9,0,7,0,2,4] [] [] t179632 = true := by
  dsimp only [t179632, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t204830_ok]
  decide +kernel
def t179631 : CertTree := (.dual 9998 [(667,p 0x2a520e4c731439882c518820c2),(666,p 0x2a520e44731439882c418820c2)] [])
theorem t179631_ok : checkTreeNode 11 72 12 [3,5,0,1,9,0,7,0,2,4] [11] [] t179631 = true := by
  decide +kernel
def t179630 : CertTree := (.branch false t204827 [(2,t204828),(4,t204829)])
theorem t179630_ok : checkTreeNode 11 72 12 [3,5,0,1,0,7,10,9,2,4] [] [] t179630 = true := by
  dsimp only [t179630, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t204827_ok,t204828_ok,t204829_ok]
  decide +kernel
def t179629 : CertTree := (.branch false t204824 [(2,t204825),(7,t204826)])
theorem t179629_ok : checkTreeNode 11 72 12 [3,5,0,1,10,7,9,0,2,4] [] [] t179629 = true := by
  dsimp only [t179629, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t204824_ok,t204825_ok,t204826_ok]
  decide +kernel
def t179628 : CertTree := (.conflictDup 3 6 7 10)
theorem t179628_ok : checkTreeNode 11 72 12 [3,5,0,1,9,7,0,11,2,4] [] [] t179628 = true := by
  decide +kernel
def t179627 : CertTree := (.branch false t204821 [(2,t204822),(7,t204823)])
theorem t179627_ok : checkTreeNode 11 72 12 [3,5,0,1,9,7,11,0,2,4] [] [] t179627 = true := by
  dsimp only [t179627, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t204821_ok,t204822_ok,t204823_ok]
  decide +kernel
def t179626 : CertTree := (.conflictDup 1 3 4 6)
theorem t179626_ok : checkTreeNode 11 72 12 [3,5,11,1,9,7,0,0,2,4] [] [] t179626 = true := by
  decide +kernel
def t179625 : CertTree := (.dual 10001 [(667,p 0xa9e39cc2c418820c2),(2666,p 0x153c739820c6)] [])
theorem t179625_ok : checkTreeNode 11 72 12 [3,5,0,1,9,7,0,0,2,4] [11] [] t179625 = true := by
  decide +kernel
def t145926 : CertTree := (.advance 0 2 t179665)
theorem t145926_ok : checkTreeNode 11 72 11 [3,8,0,1,0,5,10,7,2,4] [] [] t145926 = true := by
  dsimp only [t145926, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t179665_ok]
  decide +kernel
def t145925 : CertTree := (.conflictDup 0 2 3 5)
theorem t145925_ok : checkTreeNode 11 72 11 [3,8,0,1,10,5,0,7,2,4] [] [] t145925 = true := by
  decide +kernel
def t145924 : CertTree := (.conflictDup 0 2 2 4)
theorem t145924_ok : checkTreeNode 11 72 11 [3,8,10,1,0,5,0,7,2,4] [] [] t145924 = true := by
  decide +kernel
def t145923 : CertTree := (.dual 30 [(1,p 0x1528e622394834518828c2),(2,p 0x1520e61e31482c418820c2),(2,p 0xf1ce61a29481c318818c2),(1,p 0x739c294a)] [])
theorem t145923_ok : checkTreeNode 11 72 11 [3,8,0,1,0,5,0,7,2,4] [10] [] t145923 = true := by
  decide +kernel
def t145922 : CertTree := (.conflictDup 5 7 7 9)
theorem t145922_ok : checkTreeNode 11 72 11 [3,0,0,1,8,5,7,10,2,4] [] [] t145922 = true := by
  decide +kernel
def t145921 : CertTree := (.dual 30 [(1,p 0x54a41c520c2105162882),(2,p 0x2a520e2106122082),(2,p 0x29080e1882),(1,p 0xa1082)] [])
theorem t145921_ok : checkTreeNode 11 72 11 [3,0,10,1,8,5,7,0,2,4] [] [] t145921 = true := by
  decide +kernel
def t145920 : CertTree := (.conflictDup 0 2 4 6)
theorem t145920_ok : checkTreeNode 11 72 11 [3,10,0,1,8,5,7,0,2,4] [] [] t145920 = true := by
  decide +kernel
def t145919 : CertTree := (.dual 30 [(1,p 0x1529071483084146962882),(2,p 0xa9483884185922082),(2,p 0xa42038e1882),(1,p 0xa1082)] [])
theorem t145919_ok : checkTreeNode 11 72 11 [3,0,0,1,8,5,7,0,2,4] [10] [] t145919 = true := by
  decide +kernel
def t145918 : CertTree := (.conflictDup 5 7 7 9)
theorem t145918_ok : checkTreeNode 11 72 11 [3,0,8,1,0,5,7,10,2,4] [] [] t145918 = true := by
  decide +kernel
def t145917 : CertTree := (.dual 16 [(1,p 0x2a520e25061a2882),(1,p 0x2a520e2506162082)] [])
theorem t145917_ok : checkTreeNode 11 72 11 [3,0,8,1,10,5,7,0,2,4] [] [] t145917 = true := by
  decide +kernel
def t145916 : CertTree := (.branch false t179662 [(4,t179663),(7,t179664)])
theorem t145916_ok : checkTreeNode 11 72 11 [3,10,8,1,0,5,7,0,2,4] [] [] t145916 = true := by
  dsimp only [t145916, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t179662_ok,t179663_ok,t179664_ok]
  decide +kernel
def t145915 : CertTree := (.dual 30 [(1,p 0x2a520e290622394818a3162882),(2,p 0x2a520e21061e314814a3122082),(2,p 0x14840d14a40e1882),(1,p 0x14a50a1082)] [])
theorem t145915_ok : checkTreeNode 11 72 11 [3,0,8,1,0,5,7,0,2,4] [10] [] t145915 = true := by
  decide +kernel
def t145914 : CertTree := (.advance 0 2 t179661)
theorem t145914_ok : checkTreeNode 11 72 11 [3,8,0,1,9,5,7,0,2,4] [] [] t145914 = true := by
  dsimp only [t145914, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t179661_ok]
  decide +kernel
def t145913 : CertTree := (.advance 0 2 t179660)
theorem t145913_ok : checkTreeNode 11 72 11 [3,8,9,1,0,5,7,0,2,4] [] [] t145913 = true := by
  dsimp only [t145913, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t179660_ok]
  decide +kernel
def t145912 : CertTree := (.conflictDup 5 7 7 10)
theorem t145912_ok : checkTreeNode 11 72 11 [3,0,7,1,0,5,10,9,2,4] [] [] t145912 = true := by
  decide +kernel
def t145911 : CertTree := (.conflictDup 4 6 7 10)
theorem t145911_ok : checkTreeNode 11 72 11 [3,0,7,1,10,5,0,9,2,4] [] [] t145911 = true := by
  decide +kernel
def t145910 : CertTree := (.advance 7 9 t179659)
theorem t145910_ok : checkTreeNode 11 72 11 [3,10,7,1,0,5,0,9,2,4] [] [] t145910 = true := by
  dsimp only [t145910, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t179659_ok]
  decide +kernel
def t145909 : CertTree := (.dual 30 [(1,p 0x1528e622394818a3162882),(2,p 0x1520e61e314814a3122082),(2,p 0x78e730d14a40e1882),(1,p 0x39ce14a50a1082)] [])
theorem t145909_ok : checkTreeNode 11 72 11 [3,0,7,1,0,5,0,9,2,4] [10] [] t145909 = true := by
  decide +kernel
def t145908 : CertTree := (.dual 10002 [(833,p 0x1e394814a3122082),(834,p 0x1a314814a3122082)] [])
theorem t145908_ok : checkTreeNode 11 72 11 [3,0,7,1,0,5,9,10,2,4] [] [] t145908 = true := by
  decide +kernel
def t145907 : CertTree := (.dual 16 [(1,p 0x2a520e25061a2882),(1,p 0x2a520e2506162082)] [])
theorem t145907_ok : checkTreeNode 11 72 11 [3,0,7,1,10,5,9,0,2,4] [] [] t145907 = true := by
  decide +kernel
def t145906 : CertTree := (.branch false t179656 [(4,t179657),(7,t179658)])
theorem t145906_ok : checkTreeNode 11 72 11 [3,10,7,1,0,5,9,0,2,4] [] [] t145906 = true := by
  dsimp only [t145906, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t179656_ok,t179657_ok,t179658_ok]
  decide +kernel
def t145905 : CertTree := (.dual 30 [(1,p 0x2a520e290622394818a3162882),(2,p 0x2a520e21061e314814a3122082),(2,p 0x14840d14a40e1882),(1,p 0x14a50a1082)] [])
theorem t145905_ok : checkTreeNode 11 72 11 [3,0,7,1,0,5,9,0,2,4] [10] [] t145905 = true := by
  decide +kernel
def t145904 : CertTree := (.conflictDup 1 3 7 10)
theorem t145904_ok : checkTreeNode 11 72 11 [3,9,7,1,0,5,0,10,2,4] [] [] t145904 = true := by
  decide +kernel
def t145903 : CertTree := (.branch false t179653 [(4,t179654),(7,t179655)])
theorem t145903_ok : checkTreeNode 11 72 11 [3,9,7,1,0,5,10,0,2,4] [] [] t145903 = true := by
  dsimp only [t145903, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t179653_ok,t179654_ok,t179655_ok]
  decide +kernel
def t145902 : CertTree := (.conflictDup 1 3 3 6)
theorem t145902_ok : checkTreeNode 11 72 11 [3,9,7,1,10,5,0,0,2,4] [] [] t145902 = true := by
  decide +kernel
def t145901 : CertTree := (.dual 30 [(1,p 0x2aa9473111ca40c51852882942),(2,p 0xaaa41cc3c62902946),(2,p 0x54f1ce61a2948),(1,p 0x739c294a)] [])
theorem t145901_ok : checkTreeNode 11 72 11 [3,9,7,1,0,5,0,0,2,4] [10] [] t145901 = true := by
  decide +kernel
def t145900 : CertTree := (.branch false t179649 [(2,t179650),(6,t179651),(7,t179652)])
theorem t145900_ok : checkTreeNode 11 72 11 [3,7,0,1,8,5,0,0,2,4] [] [] t145900 = true := by
  dsimp only [t145900, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t179649_ok,t179650_ok,t179651_ok,t179652_ok]
  decide +kernel
def t145899 : CertTree := (.branch false t179645 [(4,t179646),(6,t179647),(7,t179648)])
theorem t145899_ok : checkTreeNode 11 72 11 [3,7,8,1,0,5,0,0,2,4] [] [] t145899 = true := by
  dsimp only [t145899, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t179645_ok,t179646_ok,t179647_ok,t179648_ok]
  decide +kernel
def t145898 : CertTree := (.branch false t179641 [(2,t179642),(4,t179643),(5,t179644)])
theorem t145898_ok : checkTreeNode 11 72 11 [3,5,0,1,0,0,10,7,2,4] [] [] t145898 = true := by
  dsimp only [t145898, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t179641_ok,t179642_ok,t179643_ok,t179644_ok]
  decide +kernel
def t145897 : CertTree := (.branch false t179637 [(2,t179638),(4,t179639),(6,t179640)])
theorem t145897_ok : checkTreeNode 11 72 11 [3,5,0,1,0,10,0,7,2,4] [] [] t145897 = true := by
  dsimp only [t145897, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t179637_ok,t179638_ok,t179639_ok,t179640_ok]
  decide +kernel
def t145896 : CertTree := (.dual 4 [(1,p 0xf18c61220c4),(3,p 0x1e318c)] [])
theorem t145896_ok : checkTreeNode 11 72 11 [3,5,0,1,10,0,0,7,2,4] [] [] t145896 = true := by
  decide +kernel
def t145895 : CertTree := (.dual 10002 [(417,p 0x5533462903146),(625,p 0x5513452902946),(833,p 0x4cd3452902946),(417,p 0x89a314a),(833,p 0x1a294a),(1250,p 0x318c)] [])
theorem t145895_ok : checkTreeNode 11 72 11 [3,5,10,1,0,0,0,7,2,4] [] [] t145895 = true := by
  decide +kernel
def t145894 : CertTree := (.dual 30 [(1,p 0x2aaa2394834518828c2),(2,p 0x2a89e31482c418820c2),(2,p 0x1e79a29481c318818c2),(1,p 0x79a294a)] [])
theorem t145894_ok : checkTreeNode 11 72 11 [3,5,0,1,0,0,0,7,2,4] [10] [] t145894 = true := by
  decide +kernel
def t145893 : CertTree := (.advance 7 9 t179636)
theorem t145893_ok : checkTreeNode 11 72 11 [3,5,0,1,0,10,7,9,2,4] [] [] t145893 = true := by
  dsimp only [t145893, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t179636_ok]
  decide +kernel
def t145892 : CertTree := (.conflictDup 3 5 7 9)
theorem t145892_ok : checkTreeNode 11 72 11 [3,5,0,1,10,0,7,9,2,4] [] [] t145892 = true := by
  decide +kernel
def t145891 : CertTree := (.conflictDup 1 3 7 10)
theorem t145891_ok : checkTreeNode 11 72 11 [3,5,10,1,0,0,7,9,2,4] [] [] t145891 = true := by
  decide +kernel
def t145890 : CertTree := (.dual 30 [(1,p 0xaa2394834518828c2),(2,p 0x89e31482c418820c2),(2,p 0x79a29481c318818c2),(1,p 0x1a294a)] [])
theorem t145890_ok : checkTreeNode 11 72 11 [3,5,0,1,0,0,7,9,2,4] [10] [] t145890 = true := by
  decide +kernel
def t145889 : CertTree := (.conflictDup 5 7 7 10)
theorem t145889_ok : checkTreeNode 11 72 11 [3,5,0,1,0,9,7,10,2,4] [] [] t145889 = true := by
  decide +kernel
def t145888 : CertTree := (.advance 3 5 t179635)
theorem t145888_ok : checkTreeNode 11 72 11 [3,5,0,1,10,9,7,0,2,4] [] [] t145888 = true := by
  dsimp only [t145888, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t179635_ok]
  decide +kernel
def t145887 : CertTree := (.conflictDup 1 4 5 7)
theorem t145887_ok : checkTreeNode 11 72 11 [3,5,10,1,0,9,7,0,2,4] [] [] t145887 = true := by
  decide +kernel
def t145886 : CertTree := (.dual 7 [(1,p 0x2a520e21061e31482c418820c2)] [])
theorem t145886_ok : checkTreeNode 11 72 11 [3,5,0,1,0,9,7,0,2,4] [10] [] t145886 = true := by
  decide +kernel
def t145885 : CertTree := (.branch false t179631 [(2,t179632),(5,t179633),(7,t179634)])
theorem t145885_ok : checkTreeNode 11 72 11 [3,5,0,1,9,0,7,0,2,4] [] [] t145885 = true := by
  dsimp only [t145885, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t179631_ok,t179632_ok,t179633_ok,t179634_ok]
  decide +kernel
def t145884 : CertTree := (.advance 7 9 t179630)
theorem t145884_ok : checkTreeNode 11 72 11 [3,5,0,1,0,7,10,9,2,4] [] [] t145884 = true := by
  dsimp only [t145884, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t179630_ok]
  decide +kernel
def t145883 : CertTree := (.conflictDup 3 5 7 9)
theorem t145883_ok : checkTreeNode 11 72 11 [3,5,0,1,10,7,0,9,2,4] [] [] t145883 = true := by
  decide +kernel
def t145882 : CertTree := (.conflictDup 1 3 7 10)
theorem t145882_ok : checkTreeNode 11 72 11 [3,5,10,1,0,7,0,9,2,4] [] [] t145882 = true := by
  decide +kernel
def t145881 : CertTree := (.dual 16 [(2,p 0x1520e61e31482c418820c2),(1,p 0x1e39cc34629020c6)] [])
theorem t145881_ok : checkTreeNode 11 72 11 [3,5,0,1,0,7,0,9,2,4] [10] [] t145881 = true := by
  decide +kernel
def t145880 : CertTree := (.conflictDup 5 7 7 10)
theorem t145880_ok : checkTreeNode 11 72 11 [3,5,0,1,0,7,9,10,2,4] [] [] t145880 = true := by
  decide +kernel
def t145879 : CertTree := (.advance 3 5 t179629)
theorem t145879_ok : checkTreeNode 11 72 11 [3,5,0,1,10,7,9,0,2,4] [] [] t145879 = true := by
  dsimp only [t145879, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t179629_ok]
  decide +kernel
def t145878 : CertTree := (.conflictDup 1 4 5 7)
theorem t145878_ok : checkTreeNode 11 72 11 [3,5,10,1,0,7,9,0,2,4] [] [] t145878 = true := by
  decide +kernel
def t145877 : CertTree := (.dual 7 [(1,p 0x2a520e21061e31482c418820c2)] [])
theorem t145877_ok : checkTreeNode 11 72 11 [3,5,0,1,0,7,9,0,2,4] [10] [] t145877 = true := by
  decide +kernel
def t145876 : CertTree := (.branch false t179625 [(2,t179626),(6,t179627),(7,t179628)])
theorem t145876_ok : checkTreeNode 11 72 11 [3,5,0,1,9,7,0,0,2,4] [] [] t145876 = true := by
  dsimp only [t145876, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t179625_ok,t179626_ok,t179627_ok,t179628_ok]
  decide +kernel
def t106825 : CertTree := (.branch false t145923 [(2,t145924),(4,t145925),(6,t145926)])
theorem t106825_ok : checkTreeNode 11 72 10 [3,8,0,1,0,5,0,7,2,4] [] [] t106825 = true := by
  dsimp only [t106825, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t145923_ok,t145924_ok,t145925_ok,t145926_ok]
  decide +kernel
def t106824 : CertTree := (.branch false t145919 [(1,t145920),(2,t145921),(7,t145922)])
theorem t106824_ok : checkTreeNode 11 72 10 [3,0,0,1,8,5,7,0,2,4] [] [] t106824 = true := by
  dsimp only [t106824, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t145919_ok,t145920_ok,t145921_ok,t145922_ok]
  decide +kernel
def t106823 : CertTree := (.branch false t145915 [(1,t145916),(4,t145917),(7,t145918)])
theorem t106823_ok : checkTreeNode 11 72 10 [3,0,8,1,0,5,7,0,2,4] [] [] t106823 = true := by
  dsimp only [t106823, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t145915_ok,t145916_ok,t145917_ok,t145918_ok]
  decide +kernel
def t106822 : CertTree := (.conflictDup 0 2 7 9)
theorem t106822_ok : checkTreeNode 11 72 10 [3,8,0,1,0,5,7,9,2,4] [] [] t106822 = true := by
  decide +kernel
def t106821 : CertTree := (.advance 3 5 t145914)
theorem t106821_ok : checkTreeNode 11 72 10 [3,8,0,1,9,5,7,0,2,4] [] [] t106821 = true := by
  dsimp only [t106821, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t145914_ok]
  decide +kernel
def t106820 : CertTree := (.advance 2 4 t145913)
theorem t106820_ok : checkTreeNode 11 72 10 [3,8,9,1,0,5,7,0,2,4] [] [] t106820 = true := by
  dsimp only [t106820, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t145913_ok]
  decide +kernel
def t106819 : CertTree := (.dual 9998 [(1034,p 0x2a520e21061e39482c418820c2),(345,p 0x1521071a314824418820c2),(345,p 0x521034629020c6)] [])
theorem t106819_ok : checkTreeNode 11 72 10 [3,8,0,1,0,5,7,0,2,4] [9] [] t106819 = true := by
  decide +kernel
def t106818 : CertTree := (.branch false t145909 [(1,t145910),(4,t145911),(6,t145912)])
theorem t106818_ok : checkTreeNode 11 72 10 [3,0,7,1,0,5,0,9,2,4] [] [] t106818 = true := by
  dsimp only [t106818, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t145909_ok,t145910_ok,t145911_ok,t145912_ok]
  decide +kernel
def t106817 : CertTree := (.branch false t145905 [(1,t145906),(4,t145907),(7,t145908)])
theorem t106817_ok : checkTreeNode 11 72 10 [3,0,7,1,0,5,9,0,2,4] [] [] t106817 = true := by
  dsimp only [t106817, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t145905_ok,t145906_ok,t145907_ok,t145908_ok]
  decide +kernel
def t106816 : CertTree := (.dual 16 [(1,p 0x154c839839ca1ce4122082),(1,p 0x1544739839ca1ce4122082),(2,p 0x54f1ce60a1082)] [])
theorem t106816_ok : checkTreeNode 11 72 10 [3,0,7,1,9,5,0,0,2,4] [] [] t106816 = true := by
  decide +kernel
def t106815 : CertTree := (.branch false t145901 [(4,t145902),(6,t145903),(7,t145904)])
theorem t106815_ok : checkTreeNode 11 72 10 [3,9,7,1,0,5,0,0,2,4] [] [] t106815 = true := by
  dsimp only [t106815, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t145901_ok,t145902_ok,t145903_ok,t145904_ok]
  decide +kernel
def t106814 : CertTree := (.dual 30 [(1,p 0x55528e622394818a3162882),(2,p 0x55520e61e314814a3122082),(2,p 0x2a78e730d14a40e1882),(1,p 0x39ce14a50a1082)] [])
theorem t106814_ok : checkTreeNode 11 72 10 [3,0,7,1,0,5,0,0,2,4] [9] [] t106814 = true := by
  decide +kernel
def t106813 : CertTree := (.dual 6 [(1,p 0x1e394824418820c2)] [])
theorem t106813_ok : checkTreeNode 11 72 10 [3,7,0,1,0,5,8,9,2,4] [] [] t106813 = true := by
  decide +kernel
def t106812 : CertTree := (.conflictDup 0 2 3 5)
theorem t106812_ok : checkTreeNode 11 72 10 [3,7,0,1,9,5,8,0,2,4] [] [] t106812 = true := by
  decide +kernel
def t106811 : CertTree := (.conflictDup 0 2 2 4)
theorem t106811_ok : checkTreeNode 11 72 10 [3,7,9,1,0,5,8,0,2,4] [] [] t106811 = true := by
  decide +kernel
def t106810 : CertTree := (.dual 9998 [(1034,p 0x2a520e21061e39482c418820c2),(345,p 0x1521071a314824418820c2),(345,p 0x521034629020c6)] [])
theorem t106810_ok : checkTreeNode 11 72 10 [3,7,0,1,0,5,8,0,2,4] [9] [] t106810 = true := by
  decide +kernel
def t106809 : CertTree := (.advance 0 2 t145900)
theorem t106809_ok : checkTreeNode 11 72 10 [3,7,0,1,8,5,0,0,2,4] [] [] t106809 = true := by
  dsimp only [t106809, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t145900_ok]
  decide +kernel
def t106808 : CertTree := (.advance 0 2 t145899)
theorem t106808_ok : checkTreeNode 11 72 10 [3,7,8,1,0,5,0,0,2,4] [] [] t106808 = true := by
  dsimp only [t106808, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t145899_ok]
  decide +kernel
def t106807 : CertTree := (.branch false t145894 [(2,t145895),(4,t145896),(5,t145897),(6,t145898)])
theorem t106807_ok : checkTreeNode 11 72 10 [3,5,0,1,0,0,0,7,2,4] [] [] t106807 = true := by
  dsimp only [t106807, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t145894_ok,t145895_ok,t145896_ok,t145897_ok,t145898_ok]
  decide +kernel
def t106806 : CertTree := (.branch false t145890 [(2,t145891),(4,t145892),(5,t145893)])
theorem t106806_ok : checkTreeNode 11 72 10 [3,5,0,1,0,0,7,9,2,4] [] [] t106806 = true := by
  dsimp only [t106806, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t145890_ok,t145891_ok,t145892_ok,t145893_ok]
  decide +kernel
def t106805 : CertTree := (.branch false t145886 [(2,t145887),(4,t145888),(7,t145889)])
theorem t106805_ok : checkTreeNode 11 72 10 [3,5,0,1,0,9,7,0,2,4] [] [] t106805 = true := by
  dsimp only [t106805, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t145886_ok,t145887_ok,t145888_ok,t145889_ok]
  decide +kernel
def t106804 : CertTree := (.advance 3 5 t145885)
theorem t106804_ok : checkTreeNode 11 72 10 [3,5,0,1,9,0,7,0,2,4] [] [] t106804 = true := by
  dsimp only [t106804, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t145885_ok]
  decide +kernel
def t106803 : CertTree := (.dual 2 [(1,p 0x94207962948)] [])
theorem t106803_ok : checkTreeNode 11 72 10 [3,5,9,1,0,0,7,0,2,4] [] [] t106803 = true := by
  decide +kernel
def t106802 : CertTree := (.dual 9998 [(667,p 0x54a41c99e39482c518820c2),(666,p 0x54a41c89e39482c418820c2)] [])
theorem t106802_ok : checkTreeNode 11 72 10 [3,5,0,1,0,0,7,0,2,4] [9] [] t106802 = true := by
  decide +kernel
def t106801 : CertTree := (.branch false t145881 [(2,t145882),(4,t145883),(6,t145884)])
theorem t106801_ok : checkTreeNode 11 72 10 [3,5,0,1,0,7,0,9,2,4] [] [] t106801 = true := by
  dsimp only [t106801, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t145881_ok,t145882_ok,t145883_ok,t145884_ok]
  decide +kernel
def t106800 : CertTree := (.branch false t145877 [(2,t145878),(4,t145879),(7,t145880)])
theorem t106800_ok : checkTreeNode 11 72 10 [3,5,0,1,0,7,9,0,2,4] [] [] t106800 = true := by
  dsimp only [t106800, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t145877_ok,t145878_ok,t145879_ok,t145880_ok]
  decide +kernel
def t106799 : CertTree := (.advance 3 5 t145876)
theorem t106799_ok : checkTreeNode 11 72 10 [3,5,0,1,9,7,0,0,2,4] [] [] t106799 = true := by
  dsimp only [t106799, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t145876_ok]
  decide +kernel
def t106798 : CertTree := (.dual 3 [(1,p 0x54f1ce61a2948)] [])
theorem t106798_ok : checkTreeNode 11 72 10 [3,5,9,1,0,7,0,0,2,4] [] [] t106798 = true := by
  decide +kernel
def t106797 : CertTree := (.dual 9998 [(1034,p 0x55520e61e39482c418820c2),(345,p 0x5511ce61a314824418820c2),(345,p 0xa9e39cc34629020c6)] [])
theorem t106797_ok : checkTreeNode 11 72 10 [3,5,0,1,0,7,0,0,2,4] [9] [] t106797 = true := by
  decide +kernel
def t67512 : CertTree := (.conflictDup 5 7 7 10)
theorem t67512_ok : checkTreeNode 11 72 9 [3,0,0,1,0,5,8,7,2,4] [] [] t67512 = true := by
  decide +kernel
def t67511 : CertTree := (.conflictDup 4 6 7 10)
theorem t67511_ok : checkTreeNode 11 72 9 [3,0,0,1,8,5,0,7,2,4] [] [] t67511 = true := by
  decide +kernel
def t67510 : CertTree := (.conflictDup 2 4 7 9)
theorem t67510_ok : checkTreeNode 11 72 9 [3,0,8,1,0,5,0,7,2,4] [] [] t67510 = true := by
  decide +kernel
def t67509 : CertTree := (.advance 7 9 t106825)
theorem t67509_ok : checkTreeNode 11 72 9 [3,8,0,1,0,5,0,7,2,4] [] [] t67509 = true := by
  dsimp only [t67509, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t106825_ok]
  decide +kernel
def t67508 : CertTree := (.dual 30 [(1,p 0x2a51cc4472906962882),(2,p 0x2a41cc3c62905922082),(2,p 0x1e39cc34529038e1882),(1,p 0x39ce14a50a1082)] [])
theorem t67508_ok : checkTreeNode 11 72 9 [3,0,0,1,0,5,0,7,2,4] [8] [] t67508 = true := by
  decide +kernel
def t67507 : CertTree := (.dual 9999 [(667,p 0x3c72905962082),(666,p 0x3c72905922082),(1334,p 0x1084)] [])
theorem t67507_ok : checkTreeNode 11 72 9 [3,0,0,1,0,5,7,8,2,4] [] [] t67507 = true := by
  decide +kernel
def t67506 : CertTree := (.advance 3 5 t106824)
theorem t67506_ok : checkTreeNode 11 72 9 [3,0,0,1,8,5,7,0,2,4] [] [] t67506 = true := by
  dsimp only [t67506, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t106824_ok]
  decide +kernel
def t67505 : CertTree := (.advance 2 4 t106823)
theorem t67505_ok : checkTreeNode 11 72 9 [3,0,8,1,0,5,7,0,2,4] [] [] t67505 = true := by
  dsimp only [t67505, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t106823_ok]
  decide +kernel
def t67504 : CertTree := (.branch false t106819 [(2,t106820),(4,t106821),(7,t106822)])
theorem t67504_ok : checkTreeNode 11 72 9 [3,8,0,1,0,5,7,0,2,4] [] [] t67504 = true := by
  dsimp only [t67504, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t106819_ok,t106820_ok,t106821_ok,t106822_ok]
  decide +kernel
def t67503 : CertTree := (.dual 30 [(1,p 0x54a41c520c4472906962882),(2,p 0x54a41c420c3c62905922082),(2,p 0x521034529038e1882),(1,p 0x14a50a1082)] [])
theorem t67503_ok : checkTreeNode 11 72 9 [3,0,0,1,0,5,7,0,2,4] [8] [] t67503 = true := by
  decide +kernel
def t67502 : CertTree := (.branch false t106814 [(1,t106815),(4,t106816),(6,t106817),(7,t106818)])
theorem t67502_ok : checkTreeNode 11 72 9 [3,0,7,1,0,5,0,0,2,4] [] [] t67502 = true := by
  dsimp only [t67502, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t106814_ok,t106815_ok,t106816_ok,t106817_ok,t106818_ok]
  decide +kernel
def t67501 : CertTree := (.conflictDup 0 2 7 9)
theorem t67501_ok : checkTreeNode 11 72 9 [3,7,0,1,0,5,0,8,2,4] [] [] t67501 = true := by
  decide +kernel
def t67500 : CertTree := (.branch false t106810 [(2,t106811),(4,t106812),(7,t106813)])
theorem t67500_ok : checkTreeNode 11 72 9 [3,7,0,1,0,5,8,0,2,4] [] [] t67500 = true := by
  dsimp only [t67500, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t106810_ok,t106811_ok,t106812_ok,t106813_ok]
  decide +kernel
def t67499 : CertTree := (.advance 3 5 t106809)
theorem t67499_ok : checkTreeNode 11 72 9 [3,7,0,1,8,5,0,0,2,4] [] [] t67499 = true := by
  dsimp only [t67499, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t106809_ok]
  decide +kernel
def t67498 : CertTree := (.advance 2 4 t106808)
theorem t67498_ok : checkTreeNode 11 72 9 [3,7,8,1,0,5,0,0,2,4] [] [] t67498 = true := by
  dsimp only [t67498, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t106808_ok]
  decide +kernel
def t67497 : CertTree := (.dual 30 [(1,p 0x55528e622394834518828c2),(2,p 0x55520e61e31482c418820c2),(2,p 0x54f1ce61a29481c318818c2),(1,p 0x739c294a)] [])
theorem t67497_ok : checkTreeNode 11 72 9 [3,7,0,1,0,5,0,0,2,4] [8] [] t67497 = true := by
  decide +kernel
def t67496 : CertTree := (.advance 7 9 t106807)
theorem t67496_ok : checkTreeNode 11 72 9 [3,5,0,1,0,0,0,7,2,4] [] [] t67496 = true := by
  dsimp only [t67496, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t106807_ok]
  decide +kernel
def t67495 : CertTree := (.branch false t106802 [(2,t106803),(4,t106804),(5,t106805),(7,t106806)])
theorem t67495_ok : checkTreeNode 11 72 9 [3,5,0,1,0,0,7,0,2,4] [] [] t67495 = true := by
  dsimp only [t67495, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t106802_ok,t106803_ok,t106804_ok,t106805_ok,t106806_ok]
  decide +kernel
def t67494 : CertTree := (.branch false t106797 [(2,t106798),(4,t106799),(6,t106800),(7,t106801)])
theorem t67494_ok : checkTreeNode 11 72 9 [3,5,0,1,0,7,0,0,2,4] [] [] t67494 = true := by
  dsimp only [t67494, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t106797_ok,t106798_ok,t106799_ok,t106800_ok,t106801_ok]
  decide +kernel
def t36095 : CertTree := (.branch false t67508 [(1,t67509),(2,t67510),(4,t67511),(6,t67512)])
theorem t36095_ok : checkTreeNode 11 72 8 [3,0,0,1,0,5,0,7,2,4] [] [] t36095 = true := by
  dsimp only [t36095, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t67508_ok,t67509_ok,t67510_ok,t67511_ok,t67512_ok]
  decide +kernel
def t36094 : CertTree := (.branch false t67503 [(1,t67504),(2,t67505),(4,t67506),(7,t67507)])
theorem t36094_ok : checkTreeNode 11 72 8 [3,0,0,1,0,5,7,0,2,4] [] [] t36094 = true := by
  dsimp only [t36094, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t67503_ok,t67504_ok,t67505_ok,t67506_ok,t67507_ok]
  decide +kernel
def t36093 : CertTree := (.dual 2 [(1,p 0x133c739848a1082)] [])
theorem t36093_ok : checkTreeNode 11 72 8 [3,0,0,1,7,5,0,0,2,4] [] [] t36093 = true := by
  decide +kernel
def t36092 : CertTree := (.advance 2 4 t67502)
theorem t36092_ok : checkTreeNode 11 72 8 [3,0,7,1,0,5,0,0,2,4] [] [] t36092 = true := by
  dsimp only [t36092, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t67502_ok]
  decide +kernel
def t36091 : CertTree := (.branch false t67497 [(2,t67498),(4,t67499),(6,t67500),(7,t67501)])
theorem t36091_ok : checkTreeNode 11 72 8 [3,7,0,1,0,5,0,0,2,4] [] [] t36091 = true := by
  dsimp only [t36091, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t67497_ok,t67498_ok,t67499_ok,t67500_ok,t67501_ok]
  decide +kernel
def t36090 : CertTree := (.dual 30 [(1,p 0xaaa51cc4472906962882),(2,p 0xaaa41cc3c62905922082),(2,p 0xa9e39cc34529038e1882),(1,p 0x39ce14a50a1082)] [])
theorem t36090_ok : checkTreeNode 11 72 8 [3,0,0,1,0,5,0,0,2,4] [7] [] t36090 = true := by
  decide +kernel
def t36089 : CertTree := (.advance 0 2 t67496)
theorem t36089_ok : checkTreeNode 11 72 8 [3,5,0,1,0,0,0,7,2,4] [] [] t36089 = true := by
  dsimp only [t36089, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t67496_ok]
  decide +kernel
def t36088 : CertTree := (.advance 0 2 t67495)
theorem t36088_ok : checkTreeNode 11 72 8 [3,5,0,1,0,0,7,0,2,4] [] [] t36088 = true := by
  dsimp only [t36088, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t67495_ok]
  decide +kernel
def t36087 : CertTree := (.advance 0 2 t67494)
theorem t36087_ok : checkTreeNode 11 72 8 [3,5,0,1,0,7,0,0,2,4] [] [] t36087 = true := by
  dsimp only [t36087, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t67494_ok]
  decide +kernel
def t36086 : CertTree := (.conflictDup 0 2 3 5)
theorem t36086_ok : checkTreeNode 11 72 8 [3,5,0,1,7,0,0,0,2,4] [] [] t36086 = true := by
  decide +kernel
def t36085 : CertTree := (.conflictDup 0 2 2 4)
theorem t36085_ok : checkTreeNode 11 72 8 [3,5,7,1,0,0,0,0,2,4] [] [] t36085 = true := by
  decide +kernel
def t36084 : CertTree := (.dual 30 [(1,p 0xaaaaa2394834518828c2),(2,p 0xaaa89e31482c418820c2),(2,p 0xa9e79a29481c318818c2),(1,p 0x79a294a)] [])
theorem t36084_ok : checkTreeNode 11 72 8 [3,5,0,1,0,0,0,0,2,4] [7] [] t36084 = true := by
  decide +kernel
def t16628 : CertTree := (.branch false t36090 [(1,t36091),(2,t36092),(4,t36093),(6,t36094),(7,t36095)])
theorem t16628_ok : checkTreeNode 11 72 7 [3,0,0,1,0,5,0,0,2,4] [] [] t16628 = true := by
  dsimp only [t16628, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t36090_ok,t36091_ok,t36092_ok,t36093_ok,t36094_ok,t36095_ok]
  decide +kernel
def t16627 : CertTree := (.branch false t36084 [(2,t36085),(4,t36086),(5,t36087),(6,t36088),(7,t36089)])
theorem t16627_ok : checkTreeNode 11 72 7 [3,5,0,1,0,0,0,0,2,4] [] [] t16627 = true := by
  dsimp only [t16627, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t36084_ok,t36085_ok,t36086_ok,t36087_ok,t36088_ok,t36089_ok]
  decide +kernel
def t5851 : CertTree := (.advance 8 10 t16628)
theorem t5851_ok : checkTreeNode 11 72 6 [3,0,0,1,0,5,0,0,2,4] [] [] t5851 = true := by
  dsimp only [t5851, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t16628_ok]
  decide +kernel
def t5850 : CertTree := (.conflictDup 3 5 8 10)
theorem t5850_ok : checkTreeNode 11 72 6 [3,0,0,1,5,0,0,0,2,4] [] [] t5850 = true := by
  decide +kernel
def t5849 : CertTree := (.conflictDup 2 4 8 10)
theorem t5849_ok : checkTreeNode 11 72 6 [3,0,5,1,0,0,0,0,2,4] [] [] t5849 = true := by
  decide +kernel
def t5848 : CertTree := (.advance 8 10 t16627)
theorem t5848_ok : checkTreeNode 11 72 6 [3,5,0,1,0,0,0,0,2,4] [] [] t5848 = true := by
  dsimp only [t5848, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t16627_ok]
  decide +kernel
end Pure11L72
