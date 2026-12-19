import Pure11L72C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000

namespace Pure11L72
open LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge
open LeapsInBounds.Golomb
def t226491 : CertTree := (.conflictDup 2 5 6 10)
theorem t226491_ok : checkTreeNode 11 72 16 [1,3,15,7,5,13,10,9,2,6] [14] [] t226491 = true := by
  decide +kernel
def t226490 : CertTree := (.dual 30 [(1,p 0x34518828c2),(2,p 0x2c418820c2),(2,p 0x1c318818c2)] [])
theorem t226490_ok : checkTreeNode 11 72 16 [1,3,0,7,5,13,10,9,2,6] [15,14] [] t226490 = true := by
  decide +kernel
def t221844 : CertTree := (.conflictDup 2 4 6 9)
theorem t221844_ok : checkTreeNode 11 72 15 [1,3,14,6,11,5,8,10,2,7] [] [] t221844 = true := by
  decide +kernel
def t221843 : CertTree := (.dual 30 [(1,p 0x34518828c2),(2,p 0x2c418820c2),(2,p 0x1c318818c2)] [])
theorem t221843_ok : checkTreeNode 11 72 15 [1,3,0,6,11,5,8,10,2,7] [14] [] t221843 = true := by
  decide +kernel
def t221842 : CertTree := (.conflictDup 5 7 7 10)
theorem t221842_ok : checkTreeNode 11 72 15 [1,3,0,6,7,5,14,9,2,8] [] [] t221842 = true := by
  decide +kernel
def t221841 : CertTree := (.conflictDup 0 3 3 6)
theorem t221841_ok : checkTreeNode 11 72 15 [1,3,14,6,7,5,0,9,2,8] [] [] t221841 = true := by
  decide +kernel
def t221840 : CertTree := (.dual 30 [(1,p 0xa94730839439c834518828c2),(2,p 0x54839839ca2c418820c2),(2,p 0x1e39cc1c318818c2),(1,p 0x39ce)] [])
theorem t221840_ok : checkTreeNode 11 72 15 [1,3,0,6,7,5,0,9,2,8] [14] [] t221840 = true := by
  decide +kernel
def t221839 : CertTree := (.conflictDup 5 7 7 10)
theorem t221839_ok : checkTreeNode 11 72 15 [1,3,0,6,7,5,14,8,2,9] [] [] t221839 = true := by
  decide +kernel
def t221838 : CertTree := (.conflictDup 0 3 3 6)
theorem t221838_ok : checkTreeNode 11 72 15 [1,3,14,6,7,5,0,8,2,9] [] [] t221838 = true := by
  decide +kernel
def t221837 : CertTree := (.dual 30 [(1,p 0xa94730839439c834518828c2),(2,p 0x54839839ca2c418820c2),(2,p 0x1e39cc1c318818c2),(1,p 0x39ce)] [])
theorem t221837_ok : checkTreeNode 11 72 15 [1,3,0,6,7,5,0,8,2,9] [14] [] t221837 = true := by
  decide +kernel
def t221836 : CertTree := (.conflictDup 4 7 7 10)
theorem t221836_ok : checkTreeNode 11 72 15 [1,3,9,11,5,10,7,14,2,6] [] [] t221836 = true := by
  decide +kernel
def t221835 : CertTree := (.dual 1 [(1,p 0x4210)] [])
theorem t221835_ok : checkTreeNode 11 72 15 [1,3,9,11,5,10,7,0,2,6] [14] [] t221835 = true := by
  decide +kernel
def t221834 : CertTree := (.conflictDup 1 3 7 10)
theorem t221834_ok : checkTreeNode 11 72 15 [1,3,14,7,5,13,10,9,2,6] [] [] t221834 = true := by
  decide +kernel
def t221833 : CertTree := (.branch false t226490 [(2,t226491)])
theorem t221833_ok : checkTreeNode 11 72 15 [1,3,0,7,5,13,10,9,2,6] [14] [] t221833 = true := by
  dsimp only [t221833, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t226490_ok,t226491_ok]
  decide +kernel
def t221832 : CertTree := (.conflictDup 1 3 7 10)
theorem t221832_ok : checkTreeNode 11 72 15 [1,3,14,10,5,7,13,6,2,9] [] [] t221832 = true := by
  decide +kernel
def t221831 : CertTree := (.dual 30 [(1,p 0x34518828c2),(2,p 0x2c418820c2),(2,p 0x1c318818c2)] [])
theorem t221831_ok : checkTreeNode 11 72 15 [1,3,0,10,5,7,13,6,2,9] [14] [] t221831 = true := by
  decide +kernel
def t221830 : CertTree := (.conflictDup 1 3 7 10)
theorem t221830_ok : checkTreeNode 11 72 15 [1,3,14,7,5,10,13,6,2,9] [] [] t221830 = true := by
  decide +kernel
def t221829 : CertTree := (.dual 30 [(1,p 0x34518828c2),(2,p 0x2c418820c2),(2,p 0x1c318818c2)] [])
theorem t221829_ok : checkTreeNode 11 72 15 [1,3,0,7,5,10,13,6,2,9] [14] [] t221829 = true := by
  decide +kernel
def t210967 : CertTree := (.branch false t221843 [(2,t221844)])
theorem t210967_ok : checkTreeNode 11 72 14 [1,3,0,6,11,5,8,10,2,7] [] [] t210967 = true := by
  dsimp only [t210967, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t221843_ok,t221844_ok]
  decide +kernel
def t210966 : CertTree := (.branch false t221840 [(2,t221841),(6,t221842)])
theorem t210966_ok : checkTreeNode 11 72 14 [1,3,0,6,7,5,0,9,2,8] [] [] t210966 = true := by
  dsimp only [t210966, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t221840_ok,t221841_ok,t221842_ok]
  decide +kernel
def t210965 : CertTree := (.branch false t221837 [(2,t221838),(6,t221839)])
theorem t210965_ok : checkTreeNode 11 72 14 [1,3,0,6,7,5,0,8,2,9] [] [] t210965 = true := by
  dsimp only [t210965, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t221837_ok,t221838_ok,t221839_ok]
  decide +kernel
def t210964 : CertTree := (.branch false t221835 [(7,t221836)])
theorem t210964_ok : checkTreeNode 11 72 14 [1,3,9,11,5,10,7,0,2,6] [] [] t210964 = true := by
  dsimp only [t210964, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t221835_ok,t221836_ok]
  decide +kernel
def t210963 : CertTree := (.conflictDup 3 6 6 8)
theorem t210963_ok : checkTreeNode 11 72 14 [1,3,0,10,5,7,13,9,2,6] [] [] t210963 = true := by
  decide +kernel
def t210962 : CertTree := (.conflictDup 0 3 7 10)
theorem t210962_ok : checkTreeNode 11 72 14 [1,3,13,10,5,7,0,9,2,6] [] [] t210962 = true := by
  decide +kernel
def t210961 : CertTree := (.dual 2 [(1,p 0x1ce70e18c4)] [])
theorem t210961_ok : checkTreeNode 11 72 14 [1,3,0,10,5,7,0,9,2,6] [13] [] t210961 = true := by
  decide +kernel
def t210960 : CertTree := (.branch false t221833 [(2,t221834)])
theorem t210960_ok : checkTreeNode 11 72 14 [1,3,0,7,5,13,10,9,2,6] [] [] t210960 = true := by
  dsimp only [t210960, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t221833_ok,t221834_ok]
  decide +kernel
def t210959 : CertTree := (.conflictDup 0 3 7 10)
theorem t210959_ok : checkTreeNode 11 72 14 [1,3,13,7,5,0,10,9,2,6] [] [] t210959 = true := by
  decide +kernel
def t210958 : CertTree := (.dual 9 [(1,p 0x44731431882c518828c2)] [])
theorem t210958_ok : checkTreeNode 11 72 14 [1,3,0,7,5,0,10,9,2,6] [13] [] t210958 = true := by
  decide +kernel
def t210957 : CertTree := (.conflictDup 3 6 6 8)
theorem t210957_ok : checkTreeNode 11 72 14 [1,3,0,7,5,10,13,9,2,6] [] [] t210957 = true := by
  decide +kernel
def t210956 : CertTree := (.conflictDup 0 3 7 10)
theorem t210956_ok : checkTreeNode 11 72 14 [1,3,13,7,5,10,0,9,2,6] [] [] t210956 = true := by
  decide +kernel
def t210955 : CertTree := (.dual 2 [(1,p 0x1ce70e18c4)] [])
theorem t210955_ok : checkTreeNode 11 72 14 [1,3,0,7,5,10,0,9,2,6] [13] [] t210955 = true := by
  decide +kernel
def t210954 : CertTree := (.branch false t221831 [(2,t221832)])
theorem t210954_ok : checkTreeNode 11 72 14 [1,3,0,10,5,7,13,6,2,9] [] [] t210954 = true := by
  dsimp only [t210954, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t221831_ok,t221832_ok]
  decide +kernel
def t210953 : CertTree := (.conflictDup 0 3 7 10)
theorem t210953_ok : checkTreeNode 11 72 14 [1,3,13,10,5,7,0,6,2,9] [] [] t210953 = true := by
  decide +kernel
def t210952 : CertTree := (.dual 30 [(1,p 0xa94730839439c834518828c2),(2,p 0x54839839ca2c418820c2),(2,p 0x1e39cc1c318818c2),(1,p 0x39ce)] [])
theorem t210952_ok : checkTreeNode 11 72 14 [1,3,0,10,5,7,0,6,2,9] [13] [] t210952 = true := by
  decide +kernel
def t210951 : CertTree := (.conflictDup 4 6 6 9)
theorem t210951_ok : checkTreeNode 11 72 14 [1,3,0,7,5,13,10,6,2,9] [] [] t210951 = true := by
  decide +kernel
def t210950 : CertTree := (.conflictDup 0 3 7 10)
theorem t210950_ok : checkTreeNode 11 72 14 [1,3,13,7,5,0,10,6,2,9] [] [] t210950 = true := by
  decide +kernel
def t210949 : CertTree := (.dual 30 [(1,p 0x548314398834518828c2),(2,p 0x44731431882c418820c2),(2,p 0x1e318a1c318818c2),(1,p 0x318c)] [])
theorem t210949_ok : checkTreeNode 11 72 14 [1,3,0,7,5,0,10,6,2,9] [13] [] t210949 = true := by
  decide +kernel
def t210948 : CertTree := (.branch false t221829 [(2,t221830)])
theorem t210948_ok : checkTreeNode 11 72 14 [1,3,0,7,5,10,13,6,2,9] [] [] t210948 = true := by
  dsimp only [t210948, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t221829_ok,t221830_ok]
  decide +kernel
def t210947 : CertTree := (.conflictDup 0 3 7 10)
theorem t210947_ok : checkTreeNode 11 72 14 [1,3,13,7,5,10,0,6,2,9] [] [] t210947 = true := by
  decide +kernel
def t210946 : CertTree := (.dual 30 [(1,p 0xa94730839439c834518828c2),(2,p 0x54839839ca2c418820c2),(2,p 0x1e39cc1c318818c2),(1,p 0x39ce)] [])
theorem t210946_ok : checkTreeNode 11 72 14 [1,3,0,7,5,10,0,6,2,9] [13] [] t210946 = true := by
  decide +kernel
def t189771 : CertTree := (.conflictDup 4 6 7 10)
theorem t189771_ok : checkTreeNode 11 72 13 [1,3,0,6,12,5,11,8,2,7] [] [] t189771 = true := by
  decide +kernel
def t189770 : CertTree := (.conflictDup 1 4 6 9)
theorem t189770_ok : checkTreeNode 11 72 13 [1,3,12,6,0,5,11,8,2,7] [] [] t189770 = true := by
  decide +kernel
def t189769 : CertTree := (.dual 30 [(1,p 0x22394834518828c2),(2,p 0x1e31482c418820c2),(2,p 0x1a29481c318818c2),(1,p 0x294a)] [])
theorem t189769_ok : checkTreeNode 11 72 13 [1,3,0,6,0,5,11,8,2,7] [12] [] t189769 = true := by
  decide +kernel
def t189768 : CertTree := (.advance 5 7 t210967)
theorem t189768_ok : checkTreeNode 11 72 13 [1,3,0,6,11,5,8,10,2,7] [] [] t189768 = true := by
  dsimp only [t189768, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t210967_ok]
  decide +kernel
def t189767 : CertTree := (.conflictDup 4 6 7 10)
theorem t189767_ok : checkTreeNode 11 72 13 [1,3,0,6,12,5,11,7,2,8] [] [] t189767 = true := by
  decide +kernel
def t189766 : CertTree := (.conflictDup 2 4 6 8)
theorem t189766_ok : checkTreeNode 11 72 13 [1,3,12,6,0,5,11,7,2,8] [] [] t189766 = true := by
  decide +kernel
def t189765 : CertTree := (.dual 30 [(1,p 0x22394834518828c2),(2,p 0x1e31482c418820c2),(2,p 0x1a29481c318818c2),(1,p 0x294a)] [])
theorem t189765_ok : checkTreeNode 11 72 13 [1,3,0,6,0,5,11,7,2,8] [12] [] t189765 = true := by
  decide +kernel
def t189764 : CertTree := (.advance 3 5 t210966)
theorem t189764_ok : checkTreeNode 11 72 13 [1,3,0,6,7,5,0,9,2,8] [] [] t189764 = true := by
  dsimp only [t189764, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t210966_ok]
  decide +kernel
def t189763 : CertTree := (.advance 3 5 t210965)
theorem t189763_ok : checkTreeNode 11 72 13 [1,3,0,6,7,5,0,8,2,9] [] [] t189763 = true := by
  dsimp only [t189763, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t210965_ok]
  decide +kernel
def t189762 : CertTree := (.conflictDup 3 5 6 8)
theorem t189762_ok : checkTreeNode 11 72 13 [1,3,0,12,5,11,10,7,2,6] [] [] t189762 = true := by
  decide +kernel
def t189761 : CertTree := (.conflictDup 1 3 7 10)
theorem t189761_ok : checkTreeNode 11 72 13 [1,3,12,0,5,11,10,7,2,6] [] [] t189761 = true := by
  decide +kernel
def t189760 : CertTree := (.dual 30 [(1,p 0xf34518828c2),(2,p 0xd2c418820c2),(2,p 0xb1c318818c2),(1,p 0x2108)] [])
theorem t189760_ok : checkTreeNode 11 72 13 [1,3,0,0,5,11,10,7,2,6] [12] [] t189760 = true := by
  decide +kernel
def t189759 : CertTree := (.conflictDup 4 6 6 8)
theorem t189759_ok : checkTreeNode 11 72 13 [1,3,0,11,5,12,10,7,2,6] [] [] t189759 = true := by
  decide +kernel
def t189758 : CertTree := (.conflictDup 1 3 7 10)
theorem t189758_ok : checkTreeNode 11 72 13 [1,3,12,11,5,0,10,7,2,6] [] [] t189758 = true := by
  decide +kernel
def t189757 : CertTree := (.dual 30 [(1,p 0x548314398834518828c2),(2,p 0x44731431882c418820c2),(2,p 0x1e318a1c318818c2),(1,p 0x318c)] [])
theorem t189757_ok : checkTreeNode 11 72 13 [1,3,0,11,5,0,10,7,2,6] [12] [] t189757 = true := by
  decide +kernel
def t189756 : CertTree := (.conflictDup 4 6 7 10)
theorem t189756_ok : checkTreeNode 11 72 13 [1,3,0,10,5,12,7,9,2,6] [] [] t189756 = true := by
  decide +kernel
def t189755 : CertTree := (.conflictDup 0 3 6 8)
theorem t189755_ok : checkTreeNode 11 72 13 [1,3,12,10,5,0,7,9,2,6] [] [] t189755 = true := by
  decide +kernel
def t189754 : CertTree := (.dual 30 [(1,p 0x548314398834518828c2),(2,p 0x44731431882c418820c2),(2,p 0x1e318a1c318818c2),(1,p 0x318c)] [])
theorem t189754_ok : checkTreeNode 11 72 13 [1,3,0,10,5,0,7,9,2,6] [12] [] t189754 = true := by
  decide +kernel
def t189753 : CertTree := (.conflictDup 4 6 7 10)
theorem t189753_ok : checkTreeNode 11 72 13 [1,3,10,0,5,12,7,9,2,6] [] [] t189753 = true := by
  decide +kernel
def t189752 : CertTree := (.conflictDup 3 5 7 10)
theorem t189752_ok : checkTreeNode 11 72 13 [1,3,10,12,5,0,7,9,2,6] [] [] t189752 = true := by
  decide +kernel
def t189751 : CertTree := (.dual 30 [(1,p 0x54831478c41852082902),(2,p 0x44731468a41842082102),(2,p 0x3c63142908),(1,p 0x63182108)] [])
theorem t189751_ok : checkTreeNode 11 72 13 [1,3,10,0,5,0,7,9,2,6] [12] [] t189751 = true := by
  decide +kernel
def t189750 : CertTree := (.conflictDup 0 4 6 10)
theorem t189750_ok : checkTreeNode 11 72 13 [1,3,12,10,5,9,7,11,2,6] [] [] t189750 = true := by
  decide +kernel
def t189749 : CertTree := (.dual 30 [(1,p 0x34518828c2),(2,p 0x2c418820c2),(2,p 0x1c318818c2)] [])
theorem t189749_ok : checkTreeNode 11 72 13 [1,3,0,10,5,9,7,11,2,6] [12] [] t189749 = true := by
  decide +kernel
def t189748 : CertTree := (.conflictDup 4 6 7 9)
theorem t189748_ok : checkTreeNode 11 72 13 [1,3,0,10,5,9,7,12,2,6] [11] [] t189748 = true := by
  decide +kernel
def t189747 : CertTree := (.conflictDup 0 3 5 7)
theorem t189747_ok : checkTreeNode 11 72 13 [1,3,12,10,5,9,7,0,2,6] [11] [] t189747 = true := by
  decide +kernel
def t189746 : CertTree := (.dual 30 [(1,p 0xa94838a418420a34518828c2),(2,p 0x54a41c420c2c418820c2),(2,p 0x52101c318818c2)] [])
theorem t189746_ok : checkTreeNode 11 72 13 [1,3,0,10,5,9,7,0,2,6] [12,11] [] t189746 = true := by
  decide +kernel
def t189745 : CertTree := (.conflictDup 2 5 6 10)
theorem t189745_ok : checkTreeNode 11 72 13 [1,3,12,9,5,10,7,11,2,6] [] [] t189745 = true := by
  decide +kernel
def t189744 : CertTree := (.dual 4 [(1,p 0x1c318818c2),(1,p 0x18c6)] [])
theorem t189744_ok : checkTreeNode 11 72 13 [1,3,0,9,5,10,7,11,2,6] [12] [] t189744 = true := by
  decide +kernel
def t189743 : CertTree := (.conflictDup 3 5 7 9)
theorem t189743_ok : checkTreeNode 11 72 13 [1,3,0,9,5,10,7,12,2,6] [11] [] t189743 = true := by
  decide +kernel
def t189742 : CertTree := (.conflictDup 1 3 4 6)
theorem t189742_ok : checkTreeNode 11 72 13 [1,3,12,9,5,10,7,0,2,6] [11] [] t189742 = true := by
  decide +kernel
def t189741 : CertTree := (.dual 30 [(1,p 0xa94838a418420a34518828c2),(2,p 0x54a41c420c2c418820c2),(2,p 0x52101c318818c2)] [])
theorem t189741_ok : checkTreeNode 11 72 13 [1,3,0,9,5,10,7,0,2,6] [12,11] [] t189741 = true := by
  decide +kernel
def t189740 : CertTree := (.advance 0 3 t210964)
theorem t189740_ok : checkTreeNode 11 72 13 [1,3,9,11,5,10,7,0,2,6] [] [] t189740 = true := by
  dsimp only [t189740, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t210964_ok]
  decide +kernel
def t189739 : CertTree := (.branch false t210961 [(2,t210962),(6,t210963)])
theorem t189739_ok : checkTreeNode 11 72 13 [1,3,0,10,5,7,0,9,2,6] [] [] t189739 = true := by
  dsimp only [t189739, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t210961_ok,t210962_ok,t210963_ok]
  decide +kernel
def t189738 : CertTree := (.branch false t210958 [(2,t210959),(5,t210960)])
theorem t189738_ok : checkTreeNode 11 72 13 [1,3,0,7,5,0,10,9,2,6] [] [] t189738 = true := by
  dsimp only [t189738, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t210958_ok,t210959_ok,t210960_ok]
  decide +kernel
def t189737 : CertTree := (.branch false t210955 [(2,t210956),(6,t210957)])
theorem t189737_ok : checkTreeNode 11 72 13 [1,3,0,7,5,10,0,9,2,6] [] [] t189737 = true := by
  dsimp only [t189737, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t210955_ok,t210956_ok,t210957_ok]
  decide +kernel
def t189736 : CertTree := (.branch false t210952 [(2,t210953),(6,t210954)])
theorem t189736_ok : checkTreeNode 11 72 13 [1,3,0,10,5,7,0,6,2,9] [] [] t189736 = true := by
  dsimp only [t189736, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t210952_ok,t210953_ok,t210954_ok]
  decide +kernel
def t189735 : CertTree := (.branch false t210949 [(2,t210950),(5,t210951)])
theorem t189735_ok : checkTreeNode 11 72 13 [1,3,0,7,5,0,10,6,2,9] [] [] t189735 = true := by
  dsimp only [t189735, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t210949_ok,t210950_ok,t210951_ok]
  decide +kernel
def t189734 : CertTree := (.branch false t210946 [(2,t210947),(6,t210948)])
theorem t189734_ok : checkTreeNode 11 72 13 [1,3,0,7,5,10,0,6,2,9] [] [] t189734 = true := by
  dsimp only [t189734, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t210946_ok,t210947_ok,t210948_ok]
  decide +kernel
def t159795 : CertTree := (.branch false t189769 [(2,t189770),(4,t189771)])
theorem t159795_ok : checkTreeNode 11 72 12 [1,3,0,6,0,5,11,8,2,7] [] [] t159795 = true := by
  dsimp only [t159795, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t189769_ok,t189770_ok,t189771_ok]
  decide +kernel
def t159794 : CertTree := (.conflictDup 3 5 7 10)
theorem t159794_ok : checkTreeNode 11 72 12 [1,3,0,6,11,5,0,8,2,7] [] [] t159794 = true := by
  decide +kernel
def t159793 : CertTree := (.conflictDup 2 4 7 10)
theorem t159793_ok : checkTreeNode 11 72 12 [1,3,11,6,0,5,0,8,2,7] [] [] t159793 = true := by
  decide +kernel
def t159792 : CertTree := (.dual 30 [(1,p 0x1528e622394834518828c2),(2,p 0x1520e61e31482c418820c2),(2,p 0xf1ce61a29481c318818c2),(1,p 0x739c294a)] [])
theorem t159792_ok : checkTreeNode 11 72 12 [1,3,0,6,0,5,0,8,2,7] [11] [] t159792 = true := by
  decide +kernel
def t159791 : CertTree := (.advance 7 9 t189768)
theorem t159791_ok : checkTreeNode 11 72 12 [1,3,0,6,11,5,8,10,2,7] [] [] t159791 = true := by
  dsimp only [t159791, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t189768_ok]
  decide +kernel
def t159790 : CertTree := (.conflictDup 1 4 6 9)
theorem t159790_ok : checkTreeNode 11 72 12 [1,3,11,6,0,5,8,10,2,7] [] [] t159790 = true := by
  decide +kernel
def t159789 : CertTree := (.dual 30 [(1,p 0x22394834518828c2),(2,p 0x1e31482c418820c2),(2,p 0x1a29481c318818c2),(1,p 0x294a)] [])
theorem t159789_ok : checkTreeNode 11 72 12 [1,3,0,6,0,5,8,10,2,7] [11] [] t159789 = true := by
  decide +kernel
def t159788 : CertTree := (.conflictDup 5 7 7 9)
theorem t159788_ok : checkTreeNode 11 72 12 [1,3,0,6,10,5,8,11,2,7] [] [] t159788 = true := by
  decide +kernel
def t159787 : CertTree := (.conflictDup 0 3 4 6)
theorem t159787_ok : checkTreeNode 11 72 12 [1,3,11,6,10,5,8,0,2,7] [] [] t159787 = true := by
  decide +kernel
def t159786 : CertTree := (.dual 6 [(1,p 0x2a4a0e24418820c2)] [])
theorem t159786_ok : checkTreeNode 11 72 12 [1,3,0,6,10,5,8,0,2,7] [11] [] t159786 = true := by
  decide +kernel
def t159785 : CertTree := (.conflictDup 4 6 7 9)
theorem t159785_ok : checkTreeNode 11 72 12 [1,3,0,6,8,5,10,11,2,7] [] [] t159785 = true := by
  decide +kernel
def t159784 : CertTree := (.conflictDup 0 3 5 7)
theorem t159784_ok : checkTreeNode 11 72 12 [1,3,11,6,8,5,10,0,2,7] [] [] t159784 = true := by
  decide +kernel
def t159783 : CertTree := (.dual 30 [(1,p 0xa94838a418420a34518828c2),(2,p 0x54a41c420c2c418820c2),(2,p 0x52101c318818c2)] [])
theorem t159783_ok : checkTreeNode 11 72 12 [1,3,0,6,8,5,10,0,2,7] [11] [] t159783 = true := by
  decide +kernel
def t159782 : CertTree := (.branch false t189765 [(2,t189766),(4,t189767)])
theorem t159782_ok : checkTreeNode 11 72 12 [1,3,0,6,0,5,11,7,2,8] [] [] t159782 = true := by
  dsimp only [t159782, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t189765_ok,t189766_ok,t189767_ok]
  decide +kernel
def t159781 : CertTree := (.conflictDup 3 5 7 10)
theorem t159781_ok : checkTreeNode 11 72 12 [1,3,0,6,11,5,0,7,2,8] [] [] t159781 = true := by
  decide +kernel
def t159780 : CertTree := (.conflictDup 2 4 7 10)
theorem t159780_ok : checkTreeNode 11 72 12 [1,3,11,6,0,5,0,7,2,8] [] [] t159780 = true := by
  decide +kernel
def t159779 : CertTree := (.dual 30 [(1,p 0x1528e622394834518828c2),(2,p 0x1520e61e31482c418820c2),(2,p 0xf1ce61a29481c318818c2),(1,p 0x739c294a)] [])
theorem t159779_ok : checkTreeNode 11 72 12 [1,3,0,6,0,5,0,7,2,8] [11] [] t159779 = true := by
  decide +kernel
def t159778 : CertTree := (.conflictDup 4 7 7 10)
theorem t159778_ok : checkTreeNode 11 72 12 [1,3,0,6,9,5,7,11,2,8] [] [] t159778 = true := by
  decide +kernel
def t159777 : CertTree := (.conflictDup 0 4 4 7)
theorem t159777_ok : checkTreeNode 11 72 12 [1,3,11,6,9,5,7,0,2,8] [] [] t159777 = true := by
  decide +kernel
def t159776 : CertTree := (.dual 30 [(1,p 0xa94838a418420a34518828c2),(2,p 0x54a41c420c2c418820c2),(2,p 0x52101c318818c2)] [])
theorem t159776_ok : checkTreeNode 11 72 12 [1,3,0,6,9,5,7,0,2,8] [11] [] t159776 = true := by
  decide +kernel
def t159775 : CertTree := (.advance 4 6 t189764)
theorem t159775_ok : checkTreeNode 11 72 12 [1,3,0,6,7,5,0,9,2,8] [] [] t159775 = true := by
  dsimp only [t159775, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t189764_ok]
  decide +kernel
def t159774 : CertTree := (.conflictDup 4 7 7 10)
theorem t159774_ok : checkTreeNode 11 72 12 [1,3,0,6,7,5,9,11,2,8] [] [] t159774 = true := by
  decide +kernel
def t159773 : CertTree := (.conflictDup 1 3 5 7)
theorem t159773_ok : checkTreeNode 11 72 12 [1,3,11,6,7,5,9,0,2,8] [] [] t159773 = true := by
  decide +kernel
def t159772 : CertTree := (.dual 30 [(1,p 0xa94838a418420a34518828c2),(2,p 0x54a41c420c2c418820c2),(2,p 0x52101c318818c2)] [])
theorem t159772_ok : checkTreeNode 11 72 12 [1,3,0,6,7,5,9,0,2,8] [11] [] t159772 = true := by
  decide +kernel
def t159771 : CertTree := (.advance 4 6 t189763)
theorem t159771_ok : checkTreeNode 11 72 12 [1,3,0,6,7,5,0,8,2,9] [] [] t159771 = true := by
  dsimp only [t159771, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t189763_ok]
  decide +kernel
def t159770 : CertTree := (.branch false t189760 [(2,t189761),(3,t189762)])
theorem t159770_ok : checkTreeNode 11 72 12 [1,3,0,0,5,11,10,7,2,6] [] [] t159770 = true := by
  dsimp only [t159770, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t189760_ok,t189761_ok,t189762_ok]
  decide +kernel
def t159769 : CertTree := (.branch false t189757 [(2,t189758),(5,t189759)])
theorem t159769_ok : checkTreeNode 11 72 12 [1,3,0,11,5,0,10,7,2,6] [] [] t159769 = true := by
  dsimp only [t159769, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t189757_ok,t189758_ok,t189759_ok]
  decide +kernel
def t159768 : CertTree := (.conflictDup 0 3 7 10)
theorem t159768_ok : checkTreeNode 11 72 12 [1,3,11,0,5,0,10,7,2,6] [] [] t159768 = true := by
  decide +kernel
def t159767 : CertTree := (.dual 30 [(1,p 0xa90628f34518828c2),(2,p 0x88e628d2c418820c2),(2,p 0x78c628b1c318818c2),(1,p 0x63182108)] [])
theorem t159767_ok : checkTreeNode 11 72 12 [1,3,0,0,5,0,10,7,2,6] [11] [] t159767 = true := by
  decide +kernel
def t159766 : CertTree := (.branch false t189754 [(2,t189755),(5,t189756)])
theorem t159766_ok : checkTreeNode 11 72 12 [1,3,0,10,5,0,7,9,2,6] [] [] t159766 = true := by
  dsimp only [t159766, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t189754_ok,t189755_ok,t189756_ok]
  decide +kernel
def t159765 : CertTree := (.branch false t189751 [(3,t189752),(5,t189753)])
theorem t159765_ok : checkTreeNode 11 72 12 [1,3,10,0,5,0,7,9,2,6] [] [] t159765 = true := by
  dsimp only [t159765, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t189751_ok,t189752_ok,t189753_ok]
  decide +kernel
def t159764 : CertTree := (.conflictDup 3 6 6 10)
theorem t159764_ok : checkTreeNode 11 72 12 [1,3,0,11,5,9,7,10,2,6] [] [] t159764 = true := by
  decide +kernel
def t159763 : CertTree := (.conflictDup 1 3 4 6)
theorem t159763_ok : checkTreeNode 11 72 12 [1,3,11,0,5,9,7,10,2,6] [] [] t159763 = true := by
  decide +kernel
def t159762 : CertTree := (.dual 30 [(1,p 0xf34518828c2),(2,p 0xd2c418820c2),(2,p 0xb1c318818c2),(1,p 0x2108)] [])
theorem t159762_ok : checkTreeNode 11 72 12 [1,3,0,0,5,9,7,10,2,6] [11] [] t159762 = true := by
  decide +kernel
def t159761 : CertTree := (.branch false t189749 [(2,t189750)])
theorem t159761_ok : checkTreeNode 11 72 12 [1,3,0,10,5,9,7,11,2,6] [] [] t159761 = true := by
  dsimp only [t159761, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t189749_ok,t189750_ok]
  decide +kernel
def t159760 : CertTree := (.conflictDup 2 4 4 7)
theorem t159760_ok : checkTreeNode 11 72 12 [1,3,11,10,5,9,7,0,2,6] [] [] t159760 = true := by
  decide +kernel
def t159759 : CertTree := (.branch false t189746 [(2,t189747),(7,t189748)])
theorem t159759_ok : checkTreeNode 11 72 12 [1,3,0,10,5,9,7,0,2,6] [11] [] t159759 = true := by
  dsimp only [t159759, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t189746_ok,t189747_ok,t189748_ok]
  decide +kernel
def t159758 : CertTree := (.conflictDup 5 7 7 10)
theorem t159758_ok : checkTreeNode 11 72 12 [1,3,0,9,5,11,7,10,2,6] [] [] t159758 = true := by
  decide +kernel
def t159757 : CertTree := (.conflictDup 2 5 6 10)
theorem t159757_ok : checkTreeNode 11 72 12 [1,3,11,9,5,0,7,10,2,6] [] [] t159757 = true := by
  decide +kernel
def t159756 : CertTree := (.dual 30 [(1,p 0x548314398834518828c2),(2,p 0x44731431882c418820c2),(2,p 0x1e318a1c318818c2),(1,p 0x318c)] [])
theorem t159756_ok : checkTreeNode 11 72 12 [1,3,0,9,5,0,7,10,2,6] [11] [] t159756 = true := by
  decide +kernel
def t159755 : CertTree := (.branch false t189744 [(2,t189745)])
theorem t159755_ok : checkTreeNode 11 72 12 [1,3,0,9,5,10,7,11,2,6] [] [] t159755 = true := by
  dsimp only [t159755, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t189744_ok,t189745_ok]
  decide +kernel
def t159754 : CertTree := (.conflictDup 0 3 4 6)
theorem t159754_ok : checkTreeNode 11 72 12 [1,3,11,9,5,10,7,0,2,6] [] [] t159754 = true := by
  decide +kernel
def t159753 : CertTree := (.branch false t189741 [(2,t189742),(7,t189743)])
theorem t159753_ok : checkTreeNode 11 72 12 [1,3,0,9,5,10,7,0,2,6] [11] [] t159753 = true := by
  dsimp only [t159753, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t189741_ok,t189742_ok,t189743_ok]
  decide +kernel
def t159752 : CertTree := (.conflictDup 0 3 7 9)
theorem t159752_ok : checkTreeNode 11 72 12 [1,3,9,0,5,10,7,11,2,6] [] [] t159752 = true := by
  decide +kernel
def t159751 : CertTree := (.advance 1 3 t189740)
theorem t159751_ok : checkTreeNode 11 72 12 [1,3,9,11,5,10,7,0,2,6] [] [] t159751 = true := by
  dsimp only [t159751, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t189740_ok]
  decide +kernel
def t159750 : CertTree := (.dual 2 [(1,p 0x94202908)] [])
theorem t159750_ok : checkTreeNode 11 72 12 [1,3,9,0,5,10,7,0,2,6] [11] [] t159750 = true := by
  decide +kernel
def t159749 : CertTree := (.conflictDup 2 4 7 10)
theorem t159749_ok : checkTreeNode 11 72 12 [1,3,9,10,5,0,7,11,2,6] [] [] t159749 = true := by
  decide +kernel
def t159748 : CertTree := (.conflictDup 0 4 4 7)
theorem t159748_ok : checkTreeNode 11 72 12 [1,3,9,10,5,11,7,0,2,6] [] [] t159748 = true := by
  decide +kernel
def t159747 : CertTree := (.dual 30 [(1,p 0x54a41ca9062873103186),(2,p 0x2a520e4473143188),(2,p 0x29081e318a),(1,p 0x318c)] [])
theorem t159747_ok : checkTreeNode 11 72 12 [1,3,9,10,5,0,7,0,2,6] [11] [] t159747 = true := by
  decide +kernel
def t159746 : CertTree := (.advance 4 6 t189739)
theorem t159746_ok : checkTreeNode 11 72 12 [1,3,0,10,5,7,0,9,2,6] [] [] t159746 = true := by
  dsimp only [t159746, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t189739_ok]
  decide +kernel
def t159745 : CertTree := (.conflictDup 3 6 6 9)
theorem t159745_ok : checkTreeNode 11 72 12 [1,3,0,10,5,7,9,11,2,6] [] [] t159745 = true := by
  decide +kernel
def t159744 : CertTree := (.conflictDup 2 4 4 7)
theorem t159744_ok : checkTreeNode 11 72 12 [1,3,11,10,5,7,9,0,2,6] [] [] t159744 = true := by
  decide +kernel
def t159743 : CertTree := (.dual 4 [(1,p 0x4a101c318818c2),(1,p 0x942018c6)] [])
theorem t159743_ok : checkTreeNode 11 72 12 [1,3,0,10,5,7,9,0,2,6] [11] [] t159743 = true := by
  decide +kernel
def t159742 : CertTree := (.conflictDup 1 3 7 9)
theorem t159742_ok : checkTreeNode 11 72 12 [1,3,10,0,5,7,9,11,2,6] [] [] t159742 = true := by
  decide +kernel
def t159741 : CertTree := (.conflictDup 3 5 5 7)
theorem t159741_ok : checkTreeNode 11 72 12 [1,3,10,11,5,7,9,0,2,6] [] [] t159741 = true := by
  decide +kernel
def t159740 : CertTree := (.dual 9 [(1,p 0x29081a2906),(2,p 0xa4202908)] [])
theorem t159740_ok : checkTreeNode 11 72 12 [1,3,10,0,5,7,9,0,2,6] [11] [] t159740 = true := by
  decide +kernel
def t159739 : CertTree := (.conflictDup 3 6 6 8)
theorem t159739_ok : checkTreeNode 11 72 12 [1,3,0,9,5,7,10,11,2,6] [] [] t159739 = true := by
  decide +kernel
def t159738 : CertTree := (.conflictDup 1 3 3 5)
theorem t159738_ok : checkTreeNode 11 72 12 [1,3,11,9,5,7,10,0,2,6] [] [] t159738 = true := by
  decide +kernel
def t159737 : CertTree := (.dual 4 [(1,p 0x4a101c318818c2),(1,p 0x942018c6)] [])
theorem t159737_ok : checkTreeNode 11 72 12 [1,3,0,9,5,7,10,0,2,6] [11] [] t159737 = true := by
  decide +kernel
def t159736 : CertTree := (.advance 3 5 t189738)
theorem t159736_ok : checkTreeNode 11 72 12 [1,3,0,7,5,0,10,9,2,6] [] [] t159736 = true := by
  dsimp only [t159736, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t189738_ok]
  decide +kernel
def t159735 : CertTree := (.advance 3 5 t189737)
theorem t159735_ok : checkTreeNode 11 72 12 [1,3,0,7,5,10,0,9,2,6] [] [] t159735 = true := by
  dsimp only [t159735, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t189737_ok]
  decide +kernel
def t159734 : CertTree := (.conflictDup 5 7 7 10)
theorem t159734_ok : checkTreeNode 11 72 12 [1,3,0,7,5,10,9,11,2,6] [] [] t159734 = true := by
  decide +kernel
def t159733 : CertTree := (.conflictDup 0 3 4 6)
theorem t159733_ok : checkTreeNode 11 72 12 [1,3,11,7,5,10,9,0,2,6] [] [] t159733 = true := by
  decide +kernel
def t159732 : CertTree := (.dual 9 [(1,p 0x54a41c420c2c518828c2),(2,p 0x4210)] [])
theorem t159732_ok : checkTreeNode 11 72 12 [1,3,0,7,5,10,9,0,2,6] [11] [] t159732 = true := by
  decide +kernel
def t159731 : CertTree := (.conflictDup 1 3 7 9)
theorem t159731_ok : checkTreeNode 11 72 12 [1,3,10,7,5,0,9,11,2,6] [] [] t159731 = true := by
  decide +kernel
def t159730 : CertTree := (.conflictDup 1 4 5 7)
theorem t159730_ok : checkTreeNode 11 72 12 [1,3,10,7,5,11,9,0,2,6] [] [] t159730 = true := by
  decide +kernel
def t159729 : CertTree := (.dual 30 [(1,p 0x54a41ca9062873103186),(2,p 0x2a520e4473143188),(2,p 0x29081e318a),(1,p 0x318c)] [])
theorem t159729_ok : checkTreeNode 11 72 12 [1,3,10,7,5,0,9,0,2,6] [11] [] t159729 = true := by
  decide +kernel
def t159728 : CertTree := (.conflictDup 5 7 7 10)
theorem t159728_ok : checkTreeNode 11 72 12 [1,3,0,7,5,9,10,11,2,6] [] [] t159728 = true := by
  decide +kernel
def t159727 : CertTree := (.conflictDup 1 3 4 6)
theorem t159727_ok : checkTreeNode 11 72 12 [1,3,11,7,5,9,10,0,2,6] [] [] t159727 = true := by
  decide +kernel
def t159726 : CertTree := (.dual 9 [(1,p 0x54a41c420c2c518828c2),(2,p 0x4210)] [])
theorem t159726_ok : checkTreeNode 11 72 12 [1,3,0,7,5,9,10,0,2,6] [11] [] t159726 = true := by
  decide +kernel
def t159725 : CertTree := (.advance 4 6 t189736)
theorem t159725_ok : checkTreeNode 11 72 12 [1,3,0,10,5,7,0,6,2,9] [] [] t159725 = true := by
  dsimp only [t159725, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t189736_ok]
  decide +kernel
def t159724 : CertTree := (.advance 3 5 t189735)
theorem t159724_ok : checkTreeNode 11 72 12 [1,3,0,7,5,0,10,6,2,9] [] [] t159724 = true := by
  dsimp only [t159724, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t189735_ok]
  decide +kernel
def t159723 : CertTree := (.advance 3 5 t189734)
theorem t159723_ok : checkTreeNode 11 72 12 [1,3,0,7,5,10,0,6,2,9] [] [] t159723 = true := by
  dsimp only [t159723, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t189734_ok]
  decide +kernel
def t123420 : CertTree := (.branch false t159792 [(2,t159793),(4,t159794),(6,t159795)])
theorem t123420_ok : checkTreeNode 11 72 11 [1,3,0,6,0,5,0,8,2,7] [] [] t123420 = true := by
  dsimp only [t123420, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t159792_ok,t159793_ok,t159794_ok,t159795_ok]
  decide +kernel
def t123419 : CertTree := (.branch false t159789 [(2,t159790),(4,t159791)])
theorem t123419_ok : checkTreeNode 11 72 11 [1,3,0,6,0,5,8,10,2,7] [] [] t123419 = true := by
  dsimp only [t123419, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t159789_ok,t159790_ok,t159791_ok]
  decide +kernel
def t123418 : CertTree := (.branch false t159786 [(2,t159787),(7,t159788)])
theorem t123418_ok : checkTreeNode 11 72 11 [1,3,0,6,10,5,8,0,2,7] [] [] t123418 = true := by
  dsimp only [t123418, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t159786_ok,t159787_ok,t159788_ok]
  decide +kernel
def t123417 : CertTree := (.conflictDup 1 3 5 7)
theorem t123417_ok : checkTreeNode 11 72 11 [1,3,10,6,0,5,8,0,2,7] [] [] t123417 = true := by
  decide +kernel
def t123416 : CertTree := (.dual 30 [(1,p 0x2a520e290622394834518828c2),(2,p 0x2a520e21061e31482c418820c2),(2,p 0x29081a29481c318818c2),(1,p 0x294a)] [])
theorem t123416_ok : checkTreeNode 11 72 11 [1,3,0,6,0,5,8,0,2,7] [10] [] t123416 = true := by
  decide +kernel
def t123415 : CertTree := (.conflictDup 3 6 7 10)
theorem t123415_ok : checkTreeNode 11 72 11 [1,3,0,6,8,5,0,10,2,7] [] [] t123415 = true := by
  decide +kernel
def t123414 : CertTree := (.branch false t159783 [(2,t159784),(7,t159785)])
theorem t123414_ok : checkTreeNode 11 72 11 [1,3,0,6,8,5,10,0,2,7] [] [] t123414 = true := by
  dsimp only [t123414, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t159783_ok,t159784_ok,t159785_ok]
  decide +kernel
def t123413 : CertTree := (.conflictDup 1 3 4 6)
theorem t123413_ok : checkTreeNode 11 72 11 [1,3,10,6,8,5,0,0,2,7] [] [] t123413 = true := by
  decide +kernel
def t123412 : CertTree := (.dual 30 [(1,p 0x2aa94730839439c834518828c2),(2,p 0x1554839839ca2c418820c2),(2,p 0xa9e39cc1c318818c2),(1,p 0x39ce)] [])
theorem t123412_ok : checkTreeNode 11 72 11 [1,3,0,6,8,5,0,0,2,7] [10] [] t123412 = true := by
  decide +kernel
def t123411 : CertTree := (.branch false t159779 [(2,t159780),(4,t159781),(6,t159782)])
theorem t123411_ok : checkTreeNode 11 72 11 [1,3,0,6,0,5,0,7,2,8] [] [] t123411 = true := by
  dsimp only [t123411, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t159779_ok,t159780_ok,t159781_ok,t159782_ok]
  decide +kernel
def t123410 : CertTree := (.conflictDup 3 6 7 10)
theorem t123410_ok : checkTreeNode 11 72 11 [1,3,0,6,8,5,0,7,2,10] [] [] t123410 = true := by
  decide +kernel
def t123409 : CertTree := (.conflictDup 3 6 6 9)
theorem t123409_ok : checkTreeNode 11 72 11 [1,3,0,6,8,5,10,7,2,0] [] [] t123409 = true := by
  decide +kernel
def t123408 : CertTree := (.conflictDup 1 3 4 6)
theorem t123408_ok : checkTreeNode 11 72 11 [1,3,10,6,8,5,0,7,2,0] [] [] t123408 = true := by
  decide +kernel
def t123407 : CertTree := (.dual 30 [(1,p 0xa94a48a520a94730839439c834518828c2),(2,p 0x54a524529054839839ca2c418820c2),(2,p 0x2a529229481e39cc1c318818c2),(1,p 0x54a52439ce),(9,p 0x5294)] [])
theorem t123407_ok : checkTreeNode 11 72 11 [1,3,0,6,8,5,0,7,2,0] [10] [] t123407 = true := by
  decide +kernel
def t123406 : CertTree := (.branch false t159776 [(2,t159777),(7,t159778)])
theorem t123406_ok : checkTreeNode 11 72 11 [1,3,0,6,9,5,7,0,2,8] [] [] t123406 = true := by
  dsimp only [t123406, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t159776_ok,t159777_ok,t159778_ok]
  decide +kernel
def t123405 : CertTree := (.conflictDup 5 7 7 9)
theorem t123405_ok : checkTreeNode 11 72 11 [1,3,0,6,8,5,7,10,2,9] [] [] t123405 = true := by
  decide +kernel
def t123404 : CertTree := (.conflictDup 0 4 4 7)
theorem t123404_ok : checkTreeNode 11 72 11 [1,3,10,6,8,5,7,0,2,9] [] [] t123404 = true := by
  decide +kernel
def t123403 : CertTree := (.dual 30 [(1,p 0xa94838a418420a34518828c2),(2,p 0x54a41c420c2c418820c2),(2,p 0x52101c318818c2)] [])
theorem t123403_ok : checkTreeNode 11 72 11 [1,3,0,6,8,5,7,0,2,9] [10] [] t123403 = true := by
  decide +kernel
def t123402 : CertTree := (.advance 7 9 t159775)
theorem t123402_ok : checkTreeNode 11 72 11 [1,3,0,6,7,5,0,9,2,8] [] [] t123402 = true := by
  dsimp only [t123402, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t159775_ok]
  decide +kernel
def t123401 : CertTree := (.branch false t159772 [(2,t159773),(7,t159774)])
theorem t123401_ok : checkTreeNode 11 72 11 [1,3,0,6,7,5,9,0,2,8] [] [] t123401 = true := by
  dsimp only [t123401, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t159772_ok,t159773_ok,t159774_ok]
  decide +kernel
def t123400 : CertTree := (.advance 8 10 t159771)
theorem t123400_ok : checkTreeNode 11 72 11 [1,3,0,6,7,5,0,8,2,9] [] [] t123400 = true := by
  dsimp only [t123400, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t159771_ok]
  decide +kernel
def t123399 : CertTree := (.branch false t159767 [(2,t159768),(3,t159769),(5,t159770)])
theorem t123399_ok : checkTreeNode 11 72 11 [1,3,0,0,5,0,10,7,2,6] [] [] t123399 = true := by
  dsimp only [t123399, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t159767_ok,t159768_ok,t159769_ok,t159770_ok]
  decide +kernel
def t123398 : CertTree := (.conflictDup 4 6 7 10)
theorem t123398_ok : checkTreeNode 11 72 11 [1,3,0,0,5,10,0,7,2,6] [] [] t123398 = true := by
  decide +kernel
def t123397 : CertTree := (.conflictDup 3 5 7 10)
theorem t123397_ok : checkTreeNode 11 72 11 [1,3,0,10,5,0,0,7,2,6] [] [] t123397 = true := by
  decide +kernel
def t123396 : CertTree := (.dual 1 [(1,p 0x3c63182108)] [])
theorem t123396_ok : checkTreeNode 11 72 11 [1,3,10,0,5,0,0,7,2,6] [] [] t123396 = true := by
  decide +kernel
def t123395 : CertTree := (.dual 30 [(1,p 0x2aa90628f34518828c2),(2,p 0x2a88e628d2c418820c2),(2,p 0x1e78c628b1c318818c2),(1,p 0x3c63182108)] [])
theorem t123395_ok : checkTreeNode 11 72 11 [1,3,0,0,5,0,0,7,2,6] [10] [] t123395 = true := by
  decide +kernel
def t123394 : CertTree := (.conflictDup 5 7 7 10)
theorem t123394_ok : checkTreeNode 11 72 11 [1,3,0,0,5,10,7,9,2,6] [] [] t123394 = true := by
  decide +kernel
def t123393 : CertTree := (.advance 7 9 t159766)
theorem t123393_ok : checkTreeNode 11 72 11 [1,3,0,10,5,0,7,9,2,6] [] [] t123393 = true := by
  dsimp only [t123393, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t159766_ok]
  decide +kernel
def t123392 : CertTree := (.advance 7 9 t159765)
theorem t123392_ok : checkTreeNode 11 72 11 [1,3,10,0,5,0,7,9,2,6] [] [] t123392 = true := by
  dsimp only [t123392, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t159765_ok]
  decide +kernel
def t123391 : CertTree := (.dual 30 [(1,p 0xa90628f34518828c2),(2,p 0x88e628d2c418820c2),(2,p 0x78c628b1c318818c2),(1,p 0x63182108)] [])
theorem t123391_ok : checkTreeNode 11 72 11 [1,3,0,0,5,0,7,9,2,6] [10] [] t123391 = true := by
  decide +kernel
def t123390 : CertTree := (.branch false t159762 [(2,t159763),(3,t159764)])
theorem t123390_ok : checkTreeNode 11 72 11 [1,3,0,0,5,9,7,10,2,6] [] [] t123390 = true := by
  dsimp only [t123390, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t159762_ok,t159763_ok,t159764_ok]
  decide +kernel
def t123389 : CertTree := (.branch false t159759 [(2,t159760),(7,t159761)])
theorem t123389_ok : checkTreeNode 11 72 11 [1,3,0,10,5,9,7,0,2,6] [] [] t123389 = true := by
  dsimp only [t123389, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t159759_ok,t159760_ok,t159761_ok]
  decide +kernel
def t123388 : CertTree := (.conflictDup 0 3 4 6)
theorem t123388_ok : checkTreeNode 11 72 11 [1,3,10,0,5,9,7,0,2,6] [] [] t123388 = true := by
  decide +kernel
def t123387 : CertTree := (.dual 3 [(1,p 0x990838b1c318818c2)] [])
theorem t123387_ok : checkTreeNode 11 72 11 [1,3,0,0,5,9,7,0,2,6] [10] [] t123387 = true := by
  decide +kernel
def t123386 : CertTree := (.branch false t159756 [(2,t159757),(5,t159758)])
theorem t123386_ok : checkTreeNode 11 72 11 [1,3,0,9,5,0,7,10,2,6] [] [] t123386 = true := by
  dsimp only [t123386, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t159756_ok,t159757_ok,t159758_ok]
  decide +kernel
def t123385 : CertTree := (.branch false t159753 [(2,t159754),(7,t159755)])
theorem t123385_ok : checkTreeNode 11 72 11 [1,3,0,9,5,10,7,0,2,6] [] [] t123385 = true := by
  dsimp only [t123385, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t159753_ok,t159754_ok,t159755_ok]
  decide +kernel
def t123384 : CertTree := (.conflictDup 0 3 3 5)
theorem t123384_ok : checkTreeNode 11 72 11 [1,3,10,9,5,0,7,0,2,6] [] [] t123384 = true := by
  decide +kernel
def t123383 : CertTree := (.dual 13 [(1,p 0x2a520e4c731439882c518828c2),(1,p 0x2a4a0e3c7314318824318818c2)] [])
theorem t123383_ok : checkTreeNode 11 72 11 [1,3,0,9,5,0,7,0,2,6] [10] [] t123383 = true := by
  decide +kernel
def t123382 : CertTree := (.conflictDup 1 3 7 9)
theorem t123382_ok : checkTreeNode 11 72 11 [1,3,9,0,5,0,7,10,2,6] [] [] t123382 = true := by
  decide +kernel
def t123381 : CertTree := (.branch false t159750 [(3,t159751),(7,t159752)])
theorem t123381_ok : checkTreeNode 11 72 11 [1,3,9,0,5,10,7,0,2,6] [] [] t123381 = true := by
  dsimp only [t123381, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t159750_ok,t159751_ok,t159752_ok]
  decide +kernel
def t123380 : CertTree := (.branch false t159747 [(5,t159748),(7,t159749)])
theorem t123380_ok : checkTreeNode 11 72 11 [1,3,9,10,5,0,7,0,2,6] [] [] t123380 = true := by
  dsimp only [t123380, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t159747_ok,t159748_ok,t159749_ok]
  decide +kernel
def t123379 : CertTree := (.dual 10000 [(833,p 0x2a520e3c731458a41842082102),(1667,p 0x990838f1cc5162106)] [])
theorem t123379_ok : checkTreeNode 11 72 11 [1,3,9,0,5,0,7,0,2,6] [10] [] t123379 = true := by
  decide +kernel
def t123378 : CertTree := (.conflictDup 5 7 7 10)
theorem t123378_ok : checkTreeNode 11 72 11 [1,3,0,0,5,7,10,9,2,6] [] [] t123378 = true := by
  decide +kernel
def t123377 : CertTree := (.advance 7 9 t159746)
theorem t123377_ok : checkTreeNode 11 72 11 [1,3,0,10,5,7,0,9,2,6] [] [] t123377 = true := by
  dsimp only [t123377, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t159746_ok]
  decide +kernel
def t123376 : CertTree := (.dual 10000 [(3333,p 0x3c73982908),(3334,p 0x739c2108)] [])
theorem t123376_ok : checkTreeNode 11 72 11 [1,3,10,0,5,7,0,9,2,6] [] [] t123376 = true := by
  decide +kernel
def t123375 : CertTree := (.dual 10001 [(1429,p 0x1120e60e728d24318818c2),(1428,p 0x78e730b1c318818c2)] [])
theorem t123375_ok : checkTreeNode 11 72 11 [1,3,0,0,5,7,0,9,2,6] [10] [] t123375 = true := by
  decide +kernel
def t123374 : CertTree := (.conflictDup 4 6 7 9)
theorem t123374_ok : checkTreeNode 11 72 11 [1,3,0,0,5,7,9,10,2,6] [] [] t123374 = true := by
  decide +kernel
def t123373 : CertTree := (.branch false t159743 [(2,t159744),(7,t159745)])
theorem t123373_ok : checkTreeNode 11 72 11 [1,3,0,10,5,7,9,0,2,6] [] [] t123373 = true := by
  dsimp only [t123373, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t159743_ok,t159744_ok,t159745_ok]
  decide +kernel
def t123372 : CertTree := (.branch false t159740 [(3,t159741),(7,t159742)])
theorem t123372_ok : checkTreeNode 11 72 11 [1,3,10,0,5,7,9,0,2,6] [] [] t123372 = true := by
  dsimp only [t123372, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t159740_ok,t159741_ok,t159742_ok]
  decide +kernel
def t123371 : CertTree := (.dual 3 [(1,p 0x990838b1c318818c2)] [])
theorem t123371_ok : checkTreeNode 11 72 11 [1,3,0,0,5,7,9,0,2,6] [10] [] t123371 = true := by
  decide +kernel
def t123370 : CertTree := (.conflictDup 4 6 7 9)
theorem t123370_ok : checkTreeNode 11 72 11 [1,3,0,9,5,7,0,10,2,6] [] [] t123370 = true := by
  decide +kernel
def t123369 : CertTree := (.branch false t159737 [(2,t159738),(7,t159739)])
theorem t123369_ok : checkTreeNode 11 72 11 [1,3,0,9,5,7,10,0,2,6] [] [] t123369 = true := by
  dsimp only [t123369, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t159737_ok,t159738_ok,t159739_ok]
  decide +kernel
def t123368 : CertTree := (.conflictDup 0 3 3 5)
theorem t123368_ok : checkTreeNode 11 72 11 [1,3,10,9,5,7,0,0,2,6] [] [] t123368 = true := by
  decide +kernel
def t123367 : CertTree := (.dual 5 [(1,p 0xa9e39cc24318818c2),(1,p 0x133c739818c6)] [])
theorem t123367_ok : checkTreeNode 11 72 11 [1,3,0,9,5,7,0,0,2,6] [10] [] t123367 = true := by
  decide +kernel
def t123366 : CertTree := (.advance 7 9 t159736)
theorem t123366_ok : checkTreeNode 11 72 11 [1,3,0,7,5,0,10,9,2,6] [] [] t123366 = true := by
  dsimp only [t123366, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t159736_ok]
  decide +kernel
def t123365 : CertTree := (.advance 7 9 t159735)
theorem t123365_ok : checkTreeNode 11 72 11 [1,3,0,7,5,10,0,9,2,6] [] [] t123365 = true := by
  dsimp only [t123365, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t159735_ok]
  decide +kernel
def t123364 : CertTree := (.conflictDup 2 4 7 10)
theorem t123364_ok : checkTreeNode 11 72 11 [1,3,10,7,5,0,0,9,2,6] [] [] t123364 = true := by
  decide +kernel
def t123363 : CertTree := (.dual 16 [(1,p 0x1544631431882c518828c2),(1,p 0x113c631431882c418820c2),(7,p 0x1e318c)] [])
theorem t123363_ok : checkTreeNode 11 72 11 [1,3,0,7,5,0,0,9,2,6] [10] [] t123363 = true := by
  decide +kernel
def t123362 : CertTree := (.conflictDup 3 5 7 9)
theorem t123362_ok : checkTreeNode 11 72 11 [1,3,0,7,5,0,9,10,2,6] [] [] t123362 = true := by
  decide +kernel
def t123361 : CertTree := (.branch false t159732 [(2,t159733),(7,t159734)])
theorem t123361_ok : checkTreeNode 11 72 11 [1,3,0,7,5,10,9,0,2,6] [] [] t123361 = true := by
  dsimp only [t123361, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t159732_ok,t159733_ok,t159734_ok]
  decide +kernel
def t123360 : CertTree := (.branch false t159729 [(5,t159730),(7,t159731)])
theorem t123360_ok : checkTreeNode 11 72 11 [1,3,10,7,5,0,9,0,2,6] [] [] t123360 = true := by
  dsimp only [t123360, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t159729_ok,t159730_ok,t159731_ok]
  decide +kernel
def t123359 : CertTree := (.dual 9998 [(833,p 0x2a520e3c731439882c518828c2),(2500,p 0x4a1034631418c6)] [])
theorem t123359_ok : checkTreeNode 11 72 11 [1,3,0,7,5,0,9,0,2,6] [10] [] t123359 = true := by
  decide +kernel
def t123358 : CertTree := (.conflictDup 3 5 7 9)
theorem t123358_ok : checkTreeNode 11 72 11 [1,3,0,7,5,9,0,10,2,6] [] [] t123358 = true := by
  decide +kernel
def t123357 : CertTree := (.branch false t159726 [(2,t159727),(7,t159728)])
theorem t123357_ok : checkTreeNode 11 72 11 [1,3,0,7,5,9,10,0,2,6] [] [] t123357 = true := by
  dsimp only [t123357, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t159726_ok,t159727_ok,t159728_ok]
  decide +kernel
def t123356 : CertTree := (.conflictDup 0 3 4 6)
theorem t123356_ok : checkTreeNode 11 72 11 [1,3,10,7,5,9,0,0,2,6] [] [] t123356 = true := by
  decide +kernel
def t123355 : CertTree := (.dual 10003 [(1429,p 0x154c739839ca2c418820c2),(1428,p 0x2639ce)] [])
theorem t123355_ok : checkTreeNode 11 72 11 [1,3,0,7,5,9,0,0,2,6] [10] [] t123355 = true := by
  decide +kernel
def t123354 : CertTree := (.dual 10000 [(3333,p 0x68c628b1c318818c2),(3334,p 0x63182108)] [])
theorem t123354_ok : checkTreeNode 11 72 11 [1,3,0,0,5,0,10,6,2,7] [] [] t123354 = true := by
  decide +kernel
def t123353 : CertTree := (.conflictDup 4 6 7 10)
theorem t123353_ok : checkTreeNode 11 72 11 [1,3,0,0,5,10,0,6,2,7] [] [] t123353 = true := by
  decide +kernel
def t123352 : CertTree := (.conflictDup 3 5 7 10)
theorem t123352_ok : checkTreeNode 11 72 11 [1,3,0,10,5,0,0,6,2,7] [] [] t123352 = true := by
  decide +kernel
def t123351 : CertTree := (.dual 1 [(1,p 0x3c63182108)] [])
theorem t123351_ok : checkTreeNode 11 72 11 [1,3,10,0,5,0,0,6,2,7] [] [] t123351 = true := by
  decide +kernel
def t123350 : CertTree := (.dual 30 [(1,p 0x2aa90628f34518828c2),(2,p 0x2a88e628d2c418820c2),(2,p 0x1e78c628b1c318818c2),(1,p 0x3c63182108)] [])
theorem t123350_ok : checkTreeNode 11 72 11 [1,3,0,0,5,0,0,6,2,7] [10] [] t123350 = true := by
  decide +kernel
def t123349 : CertTree := (.conflictDup 5 7 7 10)
theorem t123349_ok : checkTreeNode 11 72 11 [1,3,0,0,5,7,10,6,2,9] [] [] t123349 = true := by
  decide +kernel
def t123348 : CertTree := (.advance 8 10 t159725)
theorem t123348_ok : checkTreeNode 11 72 11 [1,3,0,10,5,7,0,6,2,9] [] [] t123348 = true := by
  dsimp only [t123348, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t159725_ok]
  decide +kernel
def t123347 : CertTree := (.dual 2 [(1,p 0x839c2908)] [])
theorem t123347_ok : checkTreeNode 11 72 11 [1,3,10,0,5,7,0,6,2,9] [] [] t123347 = true := by
  decide +kernel
def t123346 : CertTree := (.dual 30 [(1,p 0x1528e610728f34518828c2),(2,p 0x1520e60e728d2c418820c2),(2,p 0x78e730b1c318818c2),(1,p 0x739c2108)] [])
theorem t123346_ok : checkTreeNode 11 72 11 [1,3,0,0,5,7,0,6,2,9] [10] [] t123346 = true := by
  decide +kernel
def t123345 : CertTree := (.conflictDup 4 6 8 10)
theorem t123345_ok : checkTreeNode 11 72 11 [1,3,0,9,5,7,0,6,2,10] [] [] t123345 = true := by
  decide +kernel
def t123344 : CertTree := (.dual 30 [(1,p 0x15294914a40a51c528c34518828c2),(2,p 0xa94a48a520528e2c418820c2),(2,p 0x54a52452901c318818c2),(1,p 0x2a5292),(9,p 0x5294)] [])
theorem t123344_ok : checkTreeNode 11 72 11 [1,3,0,9,5,7,10,6,2,0] [] [] t123344 = true := by
  decide +kernel
def t123343 : CertTree := (.conflictDup 0 3 3 5)
theorem t123343_ok : checkTreeNode 11 72 11 [1,3,10,9,5,7,0,6,2,0] [] [] t123343 = true := by
  decide +kernel
def t123342 : CertTree := (.dual 30 [(1,p 0xa94a48a520a94730839439c834518828c2),(2,p 0x54a524529054839839ca2c418820c2),(2,p 0x2a529229481e39cc1c318818c2),(1,p 0x54a52439ce),(9,p 0x5294)] [])
theorem t123342_ok : checkTreeNode 11 72 11 [1,3,0,9,5,7,0,6,2,0] [10] [] t123342 = true := by
  decide +kernel
def t123341 : CertTree := (.advance 8 10 t159724)
theorem t123341_ok : checkTreeNode 11 72 11 [1,3,0,7,5,0,10,6,2,9] [] [] t123341 = true := by
  dsimp only [t123341, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t159724_ok]
  decide +kernel
def t123340 : CertTree := (.advance 8 10 t159723)
theorem t123340_ok : checkTreeNode 11 72 11 [1,3,0,7,5,10,0,6,2,9] [] [] t123340 = true := by
  dsimp only [t123340, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t159723_ok]
  decide +kernel
def t123339 : CertTree := (.conflictDup 2 4 7 10)
theorem t123339_ok : checkTreeNode 11 72 11 [1,3,10,7,5,0,0,6,2,9] [] [] t123339 = true := by
  decide +kernel
def t123338 : CertTree := (.dual 30 [(1,p 0x15548314398834518828c2),(2,p 0x1544731431882c418820c2),(2,p 0x79e318a1c318818c2),(1,p 0x1e318c)] [])
theorem t123338_ok : checkTreeNode 11 72 11 [1,3,0,7,5,0,0,6,2,9] [10] [] t123338 = true := by
  decide +kernel
def t123337 : CertTree := (.conflictDup 3 5 8 10)
theorem t123337_ok : checkTreeNode 11 72 11 [1,3,0,7,5,0,9,6,2,10] [] [] t123337 = true := by
  decide +kernel
def t123336 : CertTree := (.conflictDup 4 6 6 8)
theorem t123336_ok : checkTreeNode 11 72 11 [1,3,0,7,5,10,9,6,2,0] [] [] t123336 = true := by
  decide +kernel
def t123335 : CertTree := (.conflictDup 2 4 6 9)
theorem t123335_ok : checkTreeNode 11 72 11 [1,3,10,7,5,0,9,6,2,0] [] [] t123335 = true := by
  decide +kernel
def t123334 : CertTree := (.dual 30 [(1,p 0xa94a48a520528e548314398834518828c2),(2,p 0xa94a48a520528e44731431882c418820c2),(2,p 0x2a529229481e318a1c318818c2),(1,p 0x54a524318c),(9,p 0x5294)] [])
theorem t123334_ok : checkTreeNode 11 72 11 [1,3,0,7,5,0,9,6,2,0] [10] [] t123334 = true := by
  decide +kernel
def t123333 : CertTree := (.conflictDup 3 5 8 10)
theorem t123333_ok : checkTreeNode 11 72 11 [1,3,0,7,5,9,0,6,2,10] [] [] t123333 = true := by
  decide +kernel
def t123332 : CertTree := (.dual 10002 [(370,p 0xa94a48a520528e34618830c2),(618,p 0xa94a48a520528e2c518828c2),(1049,p 0x2a5292),(1296,p 0x5294)] [])
theorem t123332_ok : checkTreeNode 11 72 11 [1,3,0,7,5,9,10,6,2,0] [] [] t123332 = true := by
  decide +kernel
def t123331 : CertTree := (.conflictDup 0 3 4 6)
theorem t123331_ok : checkTreeNode 11 72 11 [1,3,10,7,5,9,0,6,2,0] [] [] t123331 = true := by
  decide +kernel
def t123330 : CertTree := (.dual 30 [(1,p 0xa94a48a520a94730839439c834518828c2),(2,p 0x54a524529054839839ca2c418820c2),(2,p 0x2a529229481e39cc1c318818c2),(1,p 0x54a52439ce),(9,p 0x5294)] [])
theorem t123330_ok : checkTreeNode 11 72 11 [1,3,0,7,5,9,0,6,2,0] [10] [] t123330 = true := by
  decide +kernel
def t84712 : CertTree := (.advance 7 9 t123420)
theorem t84712_ok : checkTreeNode 11 72 10 [1,3,0,6,0,5,0,8,2,7] [] [] t84712 = true := by
  dsimp only [t84712, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t123420_ok]
  decide +kernel
def t84711 : CertTree := (.branch false t123416 [(2,t123417),(4,t123418),(7,t123419)])
theorem t84711_ok : checkTreeNode 11 72 10 [1,3,0,6,0,5,8,0,2,7] [] [] t84711 = true := by
  dsimp only [t84711, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t123416_ok,t123417_ok,t123418_ok,t123419_ok]
  decide +kernel
def t84710 : CertTree := (.branch false t123412 [(2,t123413),(6,t123414),(7,t123415)])
theorem t84710_ok : checkTreeNode 11 72 10 [1,3,0,6,8,5,0,0,2,7] [] [] t84710 = true := by
  dsimp only [t84710, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t123412_ok,t123413_ok,t123414_ok,t123415_ok]
  decide +kernel
def t84709 : CertTree := (.advance 8 10 t123411)
theorem t84709_ok : checkTreeNode 11 72 10 [1,3,0,6,0,5,0,7,2,8] [] [] t84709 = true := by
  dsimp only [t84709, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t123411_ok]
  decide +kernel
def t84708 : CertTree := (.branch false t123407 [(2,t123408),(6,t123409),(9,t123410)])
theorem t84708_ok : checkTreeNode 11 72 10 [1,3,0,6,8,5,0,7,2,0] [] [] t84708 = true := by
  dsimp only [t84708, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t123407_ok,t123408_ok,t123409_ok,t123410_ok]
  decide +kernel
def t84707 : CertTree := (.dual 10002 [(1667,p 0x1e314824418820c2),(1666,p 0x294a)] [])
theorem t84707_ok : checkTreeNode 11 72 10 [1,3,0,6,0,5,7,9,2,8] [] [] t84707 = true := by
  decide +kernel
def t84706 : CertTree := (.advance 8 10 t123406)
theorem t84706_ok : checkTreeNode 11 72 10 [1,3,0,6,9,5,7,0,2,8] [] [] t84706 = true := by
  dsimp only [t84706, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t123406_ok]
  decide +kernel
def t84705 : CertTree := (.conflictDup 1 3 5 7)
theorem t84705_ok : checkTreeNode 11 72 10 [1,3,9,6,0,5,7,0,2,8] [] [] t84705 = true := by
  decide +kernel
def t84704 : CertTree := (.dual 30 [(1,p 0x2a520e290622394834518828c2),(2,p 0x2a520e21061e31482c418820c2),(2,p 0x29081a29481c318818c2),(1,p 0x294a)] [])
theorem t84704_ok : checkTreeNode 11 72 10 [1,3,0,6,0,5,7,0,2,8] [9] [] t84704 = true := by
  decide +kernel
def t84703 : CertTree := (.branch false t123403 [(2,t123404),(7,t123405)])
theorem t84703_ok : checkTreeNode 11 72 10 [1,3,0,6,8,5,7,0,2,9] [] [] t84703 = true := by
  dsimp only [t84703, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t123403_ok,t123404_ok,t123405_ok]
  decide +kernel
def t84702 : CertTree := (.dual 30 [(1,p 0x15294914a40a51c528c34518828c2),(2,p 0xa94a48a520528e2c418820c2),(2,p 0x54a52452901c318818c2),(1,p 0x2a5292),(9,p 0x5294)] [])
theorem t84702_ok : checkTreeNode 11 72 10 [1,3,0,6,8,5,7,9,2,0] [] [] t84702 = true := by
  decide +kernel
def t84701 : CertTree := (.conflictDup 1 3 5 7)
theorem t84701_ok : checkTreeNode 11 72 10 [1,3,9,6,8,5,7,0,2,0] [] [] t84701 = true := by
  decide +kernel
def t84700 : CertTree := (.dual 30 [(1,p 0x54a524a94838a418420a34518828c2),(2,p 0x2a529254a41c420c2c418820c2),(2,p 0x54a52452101c318818c2),(1,p 0x2a5292),(9,p 0x5294)] [])
theorem t84700_ok : checkTreeNode 11 72 10 [1,3,0,6,8,5,7,0,2,0] [9] [] t84700 = true := by
  decide +kernel
def t84699 : CertTree := (.advance 8 10 t123402)
theorem t84699_ok : checkTreeNode 11 72 10 [1,3,0,6,7,5,0,9,2,8] [] [] t84699 = true := by
  dsimp only [t84699, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t123402_ok]
  decide +kernel
def t84698 : CertTree := (.advance 8 10 t123401)
theorem t84698_ok : checkTreeNode 11 72 10 [1,3,0,6,7,5,9,0,2,8] [] [] t84698 = true := by
  dsimp only [t84698, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t123401_ok]
  decide +kernel
def t84697 : CertTree := (.conflictDup 1 3 4 6)
theorem t84697_ok : checkTreeNode 11 72 10 [1,3,9,6,7,5,0,0,2,8] [] [] t84697 = true := by
  decide +kernel
def t84696 : CertTree := (.dual 30 [(1,p 0x2aa94730839439c834518828c2),(2,p 0x1554839839ca2c418820c2),(2,p 0xa9e39cc1c318818c2),(1,p 0x39ce)] [])
theorem t84696_ok : checkTreeNode 11 72 10 [1,3,0,6,7,5,0,0,2,8] [9] [] t84696 = true := by
  decide +kernel
def t84695 : CertTree := (.advance 7 9 t123400)
theorem t84695_ok : checkTreeNode 11 72 10 [1,3,0,6,7,5,0,8,2,9] [] [] t84695 = true := by
  dsimp only [t84695, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t123400_ok]
  decide +kernel
def t84694 : CertTree := (.dual 30 [(1,p 0x15294914a40a51c528c34518828c2),(2,p 0xa94a48a520528e2c418820c2),(2,p 0x54a52452901c318818c2),(1,p 0x2a5292),(9,p 0x5294)] [])
theorem t84694_ok : checkTreeNode 11 72 10 [1,3,0,6,7,5,9,8,2,0] [] [] t84694 = true := by
  decide +kernel
def t84693 : CertTree := (.conflictDup 1 3 4 6)
theorem t84693_ok : checkTreeNode 11 72 10 [1,3,9,6,7,5,0,8,2,0] [] [] t84693 = true := by
  decide +kernel
def t84692 : CertTree := (.dual 30 [(1,p 0xa94a48a520a94730839439c834518828c2),(2,p 0x54a524529054839839ca2c418820c2),(2,p 0x2a529229481e39cc1c318818c2),(1,p 0x54a52439ce),(9,p 0x5294)] [])
theorem t84692_ok : checkTreeNode 11 72 10 [1,3,0,6,7,5,0,8,2,0] [9] [] t84692 = true := by
  decide +kernel
def t84691 : CertTree := (.branch false t123395 [(2,t123396),(3,t123397),(5,t123398),(6,t123399)])
theorem t84691_ok : checkTreeNode 11 72 10 [1,3,0,0,5,0,0,7,2,6] [] [] t84691 = true := by
  dsimp only [t84691, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t123395_ok,t123396_ok,t123397_ok,t123398_ok,t123399_ok]
  decide +kernel
def t84690 : CertTree := (.branch false t123391 [(2,t123392),(3,t123393),(5,t123394)])
theorem t84690_ok : checkTreeNode 11 72 10 [1,3,0,0,5,0,7,9,2,6] [] [] t84690 = true := by
  dsimp only [t84690, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t123391_ok,t123392_ok,t123393_ok,t123394_ok]
  decide +kernel
def t84689 : CertTree := (.branch false t123387 [(2,t123388),(3,t123389),(7,t123390)])
theorem t84689_ok : checkTreeNode 11 72 10 [1,3,0,0,5,9,7,0,2,6] [] [] t84689 = true := by
  dsimp only [t84689, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t123387_ok,t123388_ok,t123389_ok,t123390_ok]
  decide +kernel
def t84688 : CertTree := (.branch false t123383 [(2,t123384),(5,t123385),(7,t123386)])
theorem t84688_ok : checkTreeNode 11 72 10 [1,3,0,9,5,0,7,0,2,6] [] [] t84688 = true := by
  dsimp only [t84688, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t123383_ok,t123384_ok,t123385_ok,t123386_ok]
  decide +kernel
def t84687 : CertTree := (.branch false t123379 [(3,t123380),(5,t123381),(7,t123382)])
theorem t84687_ok : checkTreeNode 11 72 10 [1,3,9,0,5,0,7,0,2,6] [] [] t84687 = true := by
  dsimp only [t84687, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t123379_ok,t123380_ok,t123381_ok,t123382_ok]
  decide +kernel
def t84686 : CertTree := (.dual 10 [(1,p 0x54a41c88e628d2c418820c2),(1,p 0xa42078c628b1c318818c2),(1,p 0x63182108)] [])
theorem t84686_ok : checkTreeNode 11 72 10 [1,3,0,0,5,0,7,0,2,6] [9] [] t84686 = true := by
  decide +kernel
def t84685 : CertTree := (.branch false t123375 [(2,t123376),(3,t123377),(6,t123378)])
theorem t84685_ok : checkTreeNode 11 72 10 [1,3,0,0,5,7,0,9,2,6] [] [] t84685 = true := by
  dsimp only [t84685, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t123375_ok,t123376_ok,t123377_ok,t123378_ok]
  decide +kernel
def t84684 : CertTree := (.branch false t123371 [(2,t123372),(3,t123373),(7,t123374)])
theorem t84684_ok : checkTreeNode 11 72 10 [1,3,0,0,5,7,9,0,2,6] [] [] t84684 = true := by
  dsimp only [t84684, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t123371_ok,t123372_ok,t123373_ok,t123374_ok]
  decide +kernel
def t84683 : CertTree := (.branch false t123367 [(2,t123368),(6,t123369),(7,t123370)])
theorem t84683_ok : checkTreeNode 11 72 10 [1,3,0,9,5,7,0,0,2,6] [] [] t84683 = true := by
  dsimp only [t84683, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t123367_ok,t123368_ok,t123369_ok,t123370_ok]
  decide +kernel
def t84682 : CertTree := (.conflictDup 1 3 4 6)
theorem t84682_ok : checkTreeNode 11 72 10 [1,3,9,0,5,7,0,0,2,6] [] [] t84682 = true := by
  decide +kernel
def t84681 : CertTree := (.dual 10005 [(556,p 0x55528e614728f34618830c2),(555,p 0x54f1ce60e728d1c318818c2),(556,p 0x2a78e730b1c318818c2)] [])
theorem t84681_ok : checkTreeNode 11 72 10 [1,3,0,0,5,7,0,0,2,6] [9] [] t84681 = true := by
  decide +kernel
def t84680 : CertTree := (.branch false t123363 [(2,t123364),(5,t123365),(6,t123366)])
theorem t84680_ok : checkTreeNode 11 72 10 [1,3,0,7,5,0,0,9,2,6] [] [] t84680 = true := by
  dsimp only [t84680, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t123363_ok,t123364_ok,t123365_ok,t123366_ok]
  decide +kernel
def t84679 : CertTree := (.branch false t123359 [(2,t123360),(5,t123361),(7,t123362)])
theorem t84679_ok : checkTreeNode 11 72 10 [1,3,0,7,5,0,9,0,2,6] [] [] t84679 = true := by
  dsimp only [t84679, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t123359_ok,t123360_ok,t123361_ok,t123362_ok]
  decide +kernel
def t84678 : CertTree := (.branch false t123355 [(2,t123356),(6,t123357),(7,t123358)])
theorem t84678_ok : checkTreeNode 11 72 10 [1,3,0,7,5,9,0,0,2,6] [] [] t84678 = true := by
  dsimp only [t84678, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t123355_ok,t123356_ok,t123357_ok,t123358_ok]
  decide +kernel
def t84677 : CertTree := (.conflictDup 1 3 3 5)
theorem t84677_ok : checkTreeNode 11 72 10 [1,3,9,7,5,0,0,0,2,6] [] [] t84677 = true := by
  decide +kernel
def t84676 : CertTree := (.dual 9999 [(714,p 0x5553c731431882c518828c2),(2857,p 0x4cf34631418c6),(715,p 0x3c631818c6)] [])
theorem t84676_ok : checkTreeNode 11 72 10 [1,3,0,7,5,0,0,0,2,6] [9] [] t84676 = true := by
  decide +kernel
def t84675 : CertTree := (.branch false t123350 [(2,t123351),(3,t123352),(5,t123353),(6,t123354)])
theorem t84675_ok : checkTreeNode 11 72 10 [1,3,0,0,5,0,0,6,2,7] [] [] t84675 = true := by
  dsimp only [t84675, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t123350_ok,t123351_ok,t123352_ok,t123353_ok,t123354_ok]
  decide +kernel
def t84674 : CertTree := (.branch false t123346 [(2,t123347),(3,t123348),(6,t123349)])
theorem t84674_ok : checkTreeNode 11 72 10 [1,3,0,0,5,7,0,6,2,9] [] [] t84674 = true := by
  dsimp only [t84674, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t123346_ok,t123347_ok,t123348_ok,t123349_ok]
  decide +kernel
def t84673 : CertTree := (.dual 30 [(1,p 0x54a5245290294714a30f34518828c2),(2,p 0x2a5292294814a38d2c418820c2),(2,p 0x15294914a40b1c318818c2),(1,p 0x54a5242108),(9,p 0x5294)] [])
theorem t84673_ok : checkTreeNode 11 72 10 [1,3,0,0,5,7,9,6,2,0] [] [] t84673 = true := by
  decide +kernel
def t84672 : CertTree := (.branch false t123342 [(2,t123343),(6,t123344),(9,t123345)])
theorem t84672_ok : checkTreeNode 11 72 10 [1,3,0,9,5,7,0,6,2,0] [] [] t84672 = true := by
  dsimp only [t84672, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t123342_ok,t123343_ok,t123344_ok,t123345_ok]
  decide +kernel
def t84671 : CertTree := (.conflictDup 1 3 4 6)
theorem t84671_ok : checkTreeNode 11 72 10 [1,3,9,0,5,7,0,6,2,0] [] [] t84671 = true := by
  decide +kernel
def t84670 : CertTree := (.dual 30 [(1,p 0x15294914a41528e610728f34518828c2),(2,p 0x15294914a41520e60e728d2c418820c2),(2,p 0xa94a48a52078e730b1c318818c2),(1,p 0xa94a48739c2108),(9,p 0x5294)] [])
theorem t84670_ok : checkTreeNode 11 72 10 [1,3,0,0,5,7,0,6,2,0] [9] [] t84670 = true := by
  decide +kernel
def t84669 : CertTree := (.branch false t123338 [(2,t123339),(5,t123340),(6,t123341)])
theorem t84669_ok : checkTreeNode 11 72 10 [1,3,0,7,5,0,0,6,2,9] [] [] t84669 = true := by
  dsimp only [t84669, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t123338_ok,t123339_ok,t123340_ok,t123341_ok]
  decide +kernel
def t84668 : CertTree := (.branch false t123334 [(2,t123335),(5,t123336),(9,t123337)])
theorem t84668_ok : checkTreeNode 11 72 10 [1,3,0,7,5,0,9,6,2,0] [] [] t84668 = true := by
  dsimp only [t84668, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t123334_ok,t123335_ok,t123336_ok,t123337_ok]
  decide +kernel
def t84667 : CertTree := (.branch false t123330 [(2,t123331),(6,t123332),(9,t123333)])
theorem t84667_ok : checkTreeNode 11 72 10 [1,3,0,7,5,9,0,6,2,0] [] [] t84667 = true := by
  dsimp only [t84667, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t123330_ok,t123331_ok,t123332_ok,t123333_ok]
  decide +kernel
def t84666 : CertTree := (.conflictDup 1 3 3 5)
theorem t84666_ok : checkTreeNode 11 72 10 [1,3,9,7,5,0,0,6,2,0] [] [] t84666 = true := by
  decide +kernel
def t84665 : CertTree := (.dual 30 [(1,p 0x15294914a415548314398834518828c2),(2,p 0x15294914a41544731431882c418820c2),(2,p 0xa94a48a52079e318a1c318818c2),(1,p 0x1529491e318c),(9,p 0x5294)] [])
theorem t84665_ok : checkTreeNode 11 72 10 [1,3,0,7,5,0,0,6,2,0] [9] [] t84665 = true := by
  decide +kernel
def t50636 : CertTree := (.advance 8 10 t84712)
theorem t50636_ok : checkTreeNode 11 72 9 [1,3,0,6,0,5,0,8,2,7] [] [] t50636 = true := by
  dsimp only [t50636, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t84712_ok]
  decide +kernel
def t50635 : CertTree := (.advance 8 10 t84711)
theorem t50635_ok : checkTreeNode 11 72 9 [1,3,0,6,0,5,8,0,2,7] [] [] t50635 = true := by
  dsimp only [t50635, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t84711_ok]
  decide +kernel
def t50634 : CertTree := (.advance 8 10 t84710)
theorem t50634_ok : checkTreeNode 11 72 9 [1,3,0,6,8,5,0,0,2,7] [] [] t50634 = true := by
  dsimp only [t50634, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t84710_ok]
  decide +kernel
def t50633 : CertTree := (.dual 2 [(1,p 0x133c7398314a)] [])
theorem t50633_ok : checkTreeNode 11 72 9 [1,3,8,6,0,5,0,0,2,7] [] [] t50633 = true := by
  decide +kernel
def t50632 : CertTree := (.dual 30 [(1,p 0x55528e622394834518828c2),(2,p 0x55520e61e31482c418820c2),(2,p 0x54f1ce61a29481c318818c2),(1,p 0x739c294a)] [])
theorem t50632_ok : checkTreeNode 11 72 9 [1,3,0,6,0,5,0,0,2,7] [8] [] t50632 = true := by
  decide +kernel
def t50631 : CertTree := (.advance 7 9 t84709)
theorem t50631_ok : checkTreeNode 11 72 9 [1,3,0,6,0,5,0,7,2,8] [] [] t50631 = true := by
  dsimp only [t50631, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t84709_ok]
  decide +kernel
def t50630 : CertTree := (.dual 10002 [(1667,p 0x54a524529029471e314824418820c2),(1666,p 0x54a524294a)] [])
theorem t50630_ok : checkTreeNode 11 72 9 [1,3,0,6,0,5,8,7,2,0] [] [] t50630 = true := by
  decide +kernel
def t50629 : CertTree := (.advance 7 9 t84708)
theorem t50629_ok : checkTreeNode 11 72 9 [1,3,0,6,8,5,0,7,2,0] [] [] t50629 = true := by
  dsimp only [t50629, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t84708_ok]
  decide +kernel
def t50628 : CertTree := (.dual 5 [(1,p 0x15294914a41320e61a2948),(2,p 0xa528294a)] [])
theorem t50628_ok : checkTreeNode 11 72 9 [1,3,8,6,0,5,0,7,2,0] [] [] t50628 = true := by
  decide +kernel
def t50627 : CertTree := (.dual 30 [(1,p 0x15294914a41528e622394834518828c2),(2,p 0x15294914a41520e61e31482c418820c2),(2,p 0x15294914a40f1ce61a29481c318818c2),(1,p 0xa94a48739c294a),(9,p 0x5294)] [])
theorem t50627_ok : checkTreeNode 11 72 9 [1,3,0,6,0,5,0,7,2,0] [8] [] t50627 = true := by
  decide +kernel
def t50626 : CertTree := (.branch false t84704 [(2,t84705),(4,t84706),(7,t84707)])
theorem t50626_ok : checkTreeNode 11 72 9 [1,3,0,6,0,5,7,0,2,8] [] [] t50626 = true := by
  dsimp only [t50626, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t84704_ok,t84705_ok,t84706_ok,t84707_ok]
  decide +kernel
def t50625 : CertTree := (.dual 10002 [(1667,p 0x54a524529029471e314824418820c2),(1666,p 0x54a524294a)] [])
theorem t50625_ok : checkTreeNode 11 72 9 [1,3,0,6,0,5,7,8,2,0] [] [] t50625 = true := by
  decide +kernel
def t50624 : CertTree := (.branch false t84700 [(2,t84701),(7,t84702),(9,t84703)])
theorem t50624_ok : checkTreeNode 11 72 9 [1,3,0,6,8,5,7,0,2,0] [] [] t50624 = true := by
  dsimp only [t50624, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t84700_ok,t84701_ok,t84702_ok,t84703_ok]
  decide +kernel
def t50623 : CertTree := (.conflictDup 0 3 5 7)
theorem t50623_ok : checkTreeNode 11 72 9 [1,3,8,6,0,5,7,0,2,0] [] [] t50623 = true := by
  decide +kernel
def t50622 : CertTree := (.dual 30 [(1,p 0x1529492a520e290622394834518828c2),(2,p 0x1529492a520e21061e31482c418820c2),(2,p 0x2a529229081a29481c318818c2),(1,p 0x54a524294a),(9,p 0x5294)] [])
theorem t50622_ok : checkTreeNode 11 72 9 [1,3,0,6,0,5,7,0,2,0] [8] [] t50622 = true := by
  decide +kernel
def t50621 : CertTree := (.branch false t84696 [(2,t84697),(6,t84698),(7,t84699)])
theorem t50621_ok : checkTreeNode 11 72 9 [1,3,0,6,7,5,0,0,2,8] [] [] t50621 = true := by
  dsimp only [t50621, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t84696_ok,t84697_ok,t84698_ok,t84699_ok]
  decide +kernel
def t50620 : CertTree := (.branch false t84692 [(2,t84693),(6,t84694),(9,t84695)])
theorem t50620_ok : checkTreeNode 11 72 9 [1,3,0,6,7,5,0,8,2,0] [] [] t50620 = true := by
  dsimp only [t50620, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t84692_ok,t84693_ok,t84694_ok,t84695_ok]
  decide +kernel
def t50619 : CertTree := (.conflictDup 3 5 5 7)
theorem t50619_ok : checkTreeNode 11 72 9 [1,3,0,6,7,5,8,0,2,0] [] [] t50619 = true := by
  decide +kernel
def t50618 : CertTree := (.conflictDup 0 3 4 6)
theorem t50618_ok : checkTreeNode 11 72 9 [1,3,8,6,7,5,0,0,2,0] [] [] t50618 = true := by
  decide +kernel
def t50617 : CertTree := (.dual 30 [(1,p 0x1529492aa94730839439c834518828c2),(2,p 0xa94a49554839839ca2c418820c2),(2,p 0x54a524a9e39cc1c318818c2),(1,p 0x54a52439ce),(9,p 0x5294)] [])
theorem t50617_ok : checkTreeNode 11 72 9 [1,3,0,6,7,5,0,0,2,0] [8] [] t50617 = true := by
  decide +kernel
def t50616 : CertTree := (.advance 7 9 t84691)
theorem t50616_ok : checkTreeNode 11 72 9 [1,3,0,0,5,0,0,7,2,6] [] [] t50616 = true := by
  dsimp only [t50616, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t84691_ok]
  decide +kernel
def t50615 : CertTree := (.branch false t84686 [(2,t84687),(3,t84688),(5,t84689),(7,t84690)])
theorem t50615_ok : checkTreeNode 11 72 9 [1,3,0,0,5,0,7,0,2,6] [] [] t50615 = true := by
  dsimp only [t50615, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t84686_ok,t84687_ok,t84688_ok,t84689_ok,t84690_ok]
  decide +kernel
def t50614 : CertTree := (.branch false t84681 [(2,t84682),(3,t84683),(6,t84684),(7,t84685)])
theorem t50614_ok : checkTreeNode 11 72 9 [1,3,0,0,5,7,0,0,2,6] [] [] t50614 = true := by
  dsimp only [t50614, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t84681_ok,t84682_ok,t84683_ok,t84684_ok,t84685_ok]
  decide +kernel
def t50613 : CertTree := (.branch false t84676 [(2,t84677),(5,t84678),(6,t84679),(7,t84680)])
theorem t50613_ok : checkTreeNode 11 72 9 [1,3,0,7,5,0,0,0,2,6] [] [] t50613 = true := by
  dsimp only [t50613, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t84676_ok,t84677_ok,t84678_ok,t84679_ok,t84680_ok]
  decide +kernel
def t50612 : CertTree := (.advance 8 10 t84675)
theorem t50612_ok : checkTreeNode 11 72 9 [1,3,0,0,5,0,0,6,2,7] [] [] t50612 = true := by
  dsimp only [t50612, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t84675_ok]
  decide +kernel
def t50611 : CertTree := (.branch false t84670 [(2,t84671),(3,t84672),(6,t84673),(9,t84674)])
theorem t50611_ok : checkTreeNode 11 72 9 [1,3,0,0,5,7,0,6,2,0] [] [] t50611 = true := by
  dsimp only [t50611, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t84670_ok,t84671_ok,t84672_ok,t84673_ok,t84674_ok]
  decide +kernel
def t50610 : CertTree := (.branch false t84665 [(2,t84666),(5,t84667),(6,t84668),(9,t84669)])
theorem t50610_ok : checkTreeNode 11 72 9 [1,3,0,7,5,0,0,6,2,0] [] [] t50610 = true := by
  dsimp only [t50610, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t84665_ok,t84666_ok,t84667_ok,t84668_ok,t84669_ok]
  decide +kernel
def t25940 : CertTree := (.branch false t50632 [(2,t50633),(4,t50634),(6,t50635),(7,t50636)])
theorem t25940_ok : checkTreeNode 11 72 8 [1,3,0,6,0,5,0,0,2,7] [] [] t25940 = true := by
  dsimp only [t25940, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t50632_ok,t50633_ok,t50634_ok,t50635_ok,t50636_ok]
  decide +kernel
def t25939 : CertTree := (.branch false t50627 [(2,t50628),(4,t50629),(6,t50630),(9,t50631)])
theorem t25939_ok : checkTreeNode 11 72 8 [1,3,0,6,0,5,0,7,2,0] [] [] t25939 = true := by
  dsimp only [t25939, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t50627_ok,t50628_ok,t50629_ok,t50630_ok,t50631_ok]
  decide +kernel
def t25938 : CertTree := (.branch false t50622 [(2,t50623),(4,t50624),(7,t50625),(9,t50626)])
theorem t25938_ok : checkTreeNode 11 72 8 [1,3,0,6,0,5,7,0,2,0] [] [] t25938 = true := by
  dsimp only [t25938, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t50622_ok,t50623_ok,t50624_ok,t50625_ok,t50626_ok]
  decide +kernel
def t25937 : CertTree := (.branch false t50617 [(2,t50618),(6,t50619),(7,t50620),(9,t50621)])
theorem t25937_ok : checkTreeNode 11 72 8 [1,3,0,6,7,5,0,0,2,0] [] [] t25937 = true := by
  dsimp only [t25937, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t50617_ok,t50618_ok,t50619_ok,t50620_ok,t50621_ok]
  decide +kernel
def t25936 : CertTree := (.dual 2 [(1,p 0xa94a4933c7398314a)] [])
theorem t25936_ok : checkTreeNode 11 72 8 [1,3,7,6,0,5,0,0,2,0] [] [] t25936 = true := by
  decide +kernel
def t25935 : CertTree := (.dual 30 [(1,p 0x2a529255528e622394834518828c2),(2,p 0x2a529255520e61e31482c418820c2),(2,p 0x2a529254f1ce61a29481c318818c2),(1,p 0xa94a48739c294a),(9,p 0x5294)] [])
theorem t25935_ok : checkTreeNode 11 72 8 [1,3,0,6,0,5,0,0,2,0] [7] [] t25935 = true := by
  decide +kernel
def t25934 : CertTree := (.advance 8 10 t50616)
theorem t25934_ok : checkTreeNode 11 72 8 [1,3,0,0,5,0,0,7,2,6] [] [] t25934 = true := by
  dsimp only [t25934, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t50616_ok]
  decide +kernel
def t25933 : CertTree := (.advance 8 10 t50615)
theorem t25933_ok : checkTreeNode 11 72 8 [1,3,0,0,5,0,7,0,2,6] [] [] t25933 = true := by
  dsimp only [t25933, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t50615_ok]
  decide +kernel
def t25932 : CertTree := (.advance 8 10 t50614)
theorem t25932_ok : checkTreeNode 11 72 8 [1,3,0,0,5,7,0,0,2,6] [] [] t25932 = true := by
  dsimp only [t25932, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t50614_ok]
  decide +kernel
def t25931 : CertTree := (.advance 8 10 t50613)
theorem t25931_ok : checkTreeNode 11 72 8 [1,3,0,7,5,0,0,0,2,6] [] [] t25931 = true := by
  dsimp only [t25931, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t50613_ok]
  decide +kernel
def t25930 : CertTree := (.dual 2 [(1,p 0x133c63182108),(1,p 0x3c63182108)] [])
theorem t25930_ok : checkTreeNode 11 72 8 [1,3,7,0,5,0,0,0,2,6] [] [] t25930 = true := by
  decide +kernel
def t25929 : CertTree := (.dual 30 [(1,p 0xaaaa90628f34518828c2),(2,p 0xaaa88e628d2c418820c2),(2,p 0xa9e78c628b1c318818c2),(1,p 0x3c63182108)] [])
theorem t25929_ok : checkTreeNode 11 72 8 [1,3,0,0,5,0,0,0,2,6] [7] [] t25929 = true := by
  decide +kernel
def t25928 : CertTree := (.advance 7 9 t50612)
theorem t25928_ok : checkTreeNode 11 72 8 [1,3,0,0,5,0,0,6,2,7] [] [] t25928 = true := by
  dsimp only [t25928, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t50612_ok]
  decide +kernel
def t25927 : CertTree := (.dual 10000 [(3333,p 0xa94a48a52078c628b1c318818c2),(3334,p 0x2108)] [])
theorem t25927_ok : checkTreeNode 11 72 8 [1,3,0,0,5,0,7,6,2,0] [] [] t25927 = true := by
  decide +kernel
def t25926 : CertTree := (.advance 7 9 t50611)
theorem t25926_ok : checkTreeNode 11 72 8 [1,3,0,0,5,7,0,6,2,0] [] [] t25926 = true := by
  dsimp only [t25926, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t50611_ok]
  decide +kernel
def t25925 : CertTree := (.advance 7 9 t50610)
theorem t25925_ok : checkTreeNode 11 72 8 [1,3,0,7,5,0,0,6,2,0] [] [] t25925 = true := by
  dsimp only [t25925, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t50610_ok]
  decide +kernel
def t25924 : CertTree := (.dual 20 [(1,p 0x15294914a4134c831468a41852082902),(5,p 0x15294914a4113463142908),(1,p 0xa94a4913463142108)] [])
theorem t25924_ok : checkTreeNode 11 72 8 [1,3,7,0,5,0,0,6,2,0] [] [] t25924 = true := by
  decide +kernel
def t25923 : CertTree := (.dual 30 [(1,p 0x2a529229482aa90628f34518828c2),(2,p 0x2a529229482a88e628d2c418820c2),(2,p 0x2a529229481e78c628b1c318818c2),(1,p 0x2a52923c63182108),(9,p 0x5294)] [])
theorem t25923_ok : checkTreeNode 11 72 8 [1,3,0,0,5,0,0,6,2,0] [7] [] t25923 = true := by
  decide +kernel
def t10521 : CertTree := (.branch false t25935 [(2,t25936),(4,t25937),(6,t25938),(7,t25939),(9,t25940)])
theorem t10521_ok : checkTreeNode 11 72 7 [1,3,0,6,0,5,0,0,2,0] [] [] t10521 = true := by
  dsimp only [t10521, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t25935_ok,t25936_ok,t25937_ok,t25938_ok,t25939_ok,t25940_ok]
  decide +kernel
def t10520 : CertTree := (.dual 4 [(1,p 0xa94a4933c73986962106),(1,p 0x2a52924cf1ce6162108)] [])
theorem t10520_ok : checkTreeNode 11 72 7 [1,3,6,0,0,5,0,0,2,0] [] [] t10520 = true := by
  decide +kernel
def t10519 : CertTree := (.dual 30 [(1,p 0x54a524aaa51cc44f34518828c2),(2,p 0x54a524aaa41cc3cd2c418820c2),(2,p 0x54a524a9e39cc34b1c318818c2),(1,p 0x2a52921ce7162108),(9,p 0x5294)] [])
theorem t10519_ok : checkTreeNode 11 72 7 [1,3,0,0,0,5,0,0,2,0] [6] [] t10519 = true := by
  decide +kernel
def t10518 : CertTree := (.branch false t25929 [(2,t25930),(3,t25931),(5,t25932),(6,t25933),(7,t25934)])
theorem t10518_ok : checkTreeNode 11 72 7 [1,3,0,0,5,0,0,0,2,6] [] [] t10518 = true := by
  dsimp only [t10518, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t25929_ok,t25930_ok,t25931_ok,t25932_ok,t25933_ok,t25934_ok]
  decide +kernel
def t10517 : CertTree := (.branch false t25923 [(2,t25924),(3,t25925),(5,t25926),(6,t25927),(9,t25928)])
theorem t10517_ok : checkTreeNode 11 72 7 [1,3,0,0,5,0,0,6,2,0] [] [] t10517 = true := by
  dsimp only [t10517, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t25923_ok,t25924_ok,t25925_ok,t25926_ok,t25927_ok,t25928_ok]
  decide +kernel
end Pure11L72
