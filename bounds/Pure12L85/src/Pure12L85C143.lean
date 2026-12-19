import Pure12L85C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000

namespace Pure12L85
open LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge
open LeapsInBounds.Golomb
def t201648 : CertTree := (.conflictDup 6 8 8 11)
theorem t201648_ok : checkTreeNode 12 85 15 [1,2,0,10,9,8,4,14,5,6,7] [] [] t201648 = true := by
  decide +kernel
def t201647 : CertTree := (.conflictDup 0 3 4 6)
theorem t201647_ok : checkTreeNode 12 85 15 [1,2,14,10,9,8,4,0,5,6,7] [] [] t201647 = true := by
  decide +kernel
def t201646 : CertTree := (.dual 48 [(2,p 0xb968389418420a34518828c2),(1,p 0x5c941c420c2c418820c2),(2,p 0x5c841c420c24418820c2),(3,p 0x22420e1c318818c2),(1,p 0x4210)] [])
theorem t201646_ok : checkTreeNode 12 85 15 [1,2,0,10,9,8,4,0,5,6,7] [14] [] t201646 = true := by
  decide +kernel
def t186609 : CertTree := (.branch false t201646 [(2,t201647),(7,t201648)])
theorem t186609_ok : checkTreeNode 12 85 14 [1,2,0,10,9,8,4,0,5,6,7] [] [] t186609 = true := by
  dsimp only [t186609, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t201646_ok,t201647_ok,t201648_ok]
  decide +kernel
def t157787 : CertTree := (.advance 9 11 t186609)
theorem t157787_ok : checkTreeNode 12 85 13 [1,2,0,10,9,8,4,0,5,6,7] [] [] t157787 = true := by
  dsimp only [t157787, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t186609_ok]
  decide +kernel
def t117921 : CertTree := (.conflictDup 4 7 7 10)
theorem t117921_ok : checkTreeNode 12 85 12 [1,2,0,8,9,10,4,11,5,7,6] [] [] t117921 = true := by
  decide +kernel
def t117920 : CertTree := (.conflictDup 1 3 9 11)
theorem t117920_ok : checkTreeNode 12 85 12 [1,2,11,8,9,10,4,0,5,7,6] [] [] t117920 = true := by
  decide +kernel
def t117919 : CertTree := (.dual 48 [(2,p 0xb968389418420a34518828c2),(1,p 0x5c941c420c2c418820c2),(2,p 0x5c841c420c24418820c2),(3,p 0x22420e1c318818c2),(1,p 0x4210)] [])
theorem t117919_ok : checkTreeNode 12 85 12 [1,2,0,8,9,10,4,0,5,7,6] [11] [] t117919 = true := by
  decide +kernel
def t117918 : CertTree := (.advance 5 7 t157787)
theorem t117918_ok : checkTreeNode 12 85 12 [1,2,0,10,9,8,4,0,5,6,7] [] [] t117918 = true := by
  dsimp only [t117918, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t157787_ok]
  decide +kernel
def t117917 : CertTree := (.conflictDup 6 8 8 10)
theorem t117917_ok : checkTreeNode 12 85 12 [1,2,0,10,0,5,4,11,8,7,6] [] [] t117917 = true := by
  decide +kernel
def t117916 : CertTree := (.conflictDup 3 5 8 11)
theorem t117916_ok : checkTreeNode 12 85 12 [1,2,0,10,11,5,4,0,8,7,6] [] [] t117916 = true := by
  decide +kernel
def t117915 : CertTree := (.conflictDup 1 3 9 11)
theorem t117915_ok : checkTreeNode 12 85 12 [1,2,11,10,0,5,4,0,8,7,6] [] [] t117915 = true := by
  decide +kernel
def t117914 : CertTree := (.dual 48 [(2,p 0x2e5a0e250622394834518828c2),(1,p 0x2e4a0e21061e31482c418820c2),(2,p 0x2e420e21061e314824418820c2),(3,p 0x1121071a29481c318818c2),(1,p 0x8420294a)] [])
theorem t117914_ok : checkTreeNode 12 85 12 [1,2,0,10,0,5,4,0,8,7,6] [11] [] t117914 = true := by
  decide +kernel
def t79896 : CertTree := (.dual 48 [(2,p 0x4c8314398834518828c2),(1,p 0x44731431882c418820c2),(2,p 0x447314318824418820c2),(3,p 0x1e318a1c318818c2),(1,p 0x318c)] [])
theorem t79896_ok : checkTreeNode 12 85 11 [1,2,0,9,8,0,4,10,5,7,6] [] [] t79896 = true := by
  decide +kernel
def t79895 : CertTree := (.conflictDup 4 6 8 11)
theorem t79895_ok : checkTreeNode 12 85 11 [1,2,0,9,8,10,4,0,5,7,6] [] [] t79895 = true := by
  decide +kernel
def t79894 : CertTree := (.conflictDup 0 3 9 11)
theorem t79894_ok : checkTreeNode 12 85 11 [1,2,10,9,8,0,4,0,5,7,6] [] [] t79894 = true := by
  decide +kernel
def t79893 : CertTree := (.dual 48 [(2,p 0x2e5a0e4c8314398834518828c2),(1,p 0x2e4a0e44731431882c418820c2),(2,p 0x2e420e447314318824418820c2),(3,p 0x1121071e318a1c318818c2),(1,p 0x8420318c)] [])
theorem t79893_ok : checkTreeNode 12 85 11 [1,2,0,9,8,0,4,0,5,7,6] [10] [] t79893 = true := by
  decide +kernel
def t79892 : CertTree := (.dual 48 [(2,p 0x4c8314398834518828c2),(1,p 0x44731431882c418820c2),(2,p 0x447314318824418820c2),(3,p 0x1e318a1c318818c2),(1,p 0x318c)] [])
theorem t79892_ok : checkTreeNode 12 85 11 [1,2,0,8,9,0,4,10,5,7,6] [] [] t79892 = true := by
  decide +kernel
def t79891 : CertTree := (.branch false t117919 [(2,t117920),(7,t117921)])
theorem t79891_ok : checkTreeNode 12 85 11 [1,2,0,8,9,10,4,0,5,7,6] [] [] t79891 = true := by
  dsimp only [t79891, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t117919_ok,t117920_ok,t117921_ok]
  decide +kernel
def t79890 : CertTree := (.conflictDup 0 3 9 11)
theorem t79890_ok : checkTreeNode 12 85 11 [1,2,10,8,9,0,4,0,5,7,6] [] [] t79890 = true := by
  decide +kernel
def t79889 : CertTree := (.dual 48 [(2,p 0x2e5a0e4c8314398834518828c2),(1,p 0x2e4a0e44731431882c418820c2),(2,p 0x2e420e447314318824418820c2),(3,p 0x1121071e318a1c318818c2),(1,p 0x8420318c)] [])
theorem t79889_ok : checkTreeNode 12 85 11 [1,2,0,8,9,0,4,0,5,7,6] [10] [] t79889 = true := by
  decide +kernel
def t79888 : CertTree := (.conflictDup 6 8 9 11)
theorem t79888_ok : checkTreeNode 12 85 11 [1,2,0,0,9,7,4,10,5,8,6] [] [] t79888 = true := by
  decide +kernel
def t79887 : CertTree := (.conflictDup 3 5 8 11)
theorem t79887_ok : checkTreeNode 12 85 11 [1,2,0,10,9,7,4,0,5,8,6] [] [] t79887 = true := by
  decide +kernel
def t79886 : CertTree := (.conflictDup 0 3 8 10)
theorem t79886_ok : checkTreeNode 12 85 11 [1,2,10,0,9,7,4,0,5,8,6] [] [] t79886 = true := by
  decide +kernel
def t79885 : CertTree := (.dual 48 [(2,p 0x2e5a0e250610828f34518828c2),(1,p 0x17250710830d2c418820c2),(2,p 0x17210710830d24418820c2),(3,p 0x890838b1c318818c2),(1,p 0x84202108)] [])
theorem t79885_ok : checkTreeNode 12 85 11 [1,2,0,0,9,7,4,0,5,8,6] [10] [] t79885 = true := by
  decide +kernel
def t79884 : CertTree := (.conflictDup 6 8 9 11)
theorem t79884_ok : checkTreeNode 12 85 11 [1,2,0,9,0,7,4,10,5,8,6] [] [] t79884 = true := by
  decide +kernel
def t79883 : CertTree := (.conflictDup 3 5 8 11)
theorem t79883_ok : checkTreeNode 12 85 11 [1,2,0,9,10,7,4,0,5,8,6] [] [] t79883 = true := by
  decide +kernel
def t79882 : CertTree := (.conflictDup 2 4 8 11)
theorem t79882_ok : checkTreeNode 12 85 11 [1,2,10,9,0,7,4,0,5,8,6] [] [] t79882 = true := by
  decide +kernel
def t79881 : CertTree := (.dual 48 [(2,p 0x2e5a0e250622394834518828c2),(1,p 0x2e4a0e21061e31482c418820c2),(2,p 0x2e420e21061e314824418820c2),(3,p 0x1121071a29481c318818c2),(1,p 0x8420294a)] [])
theorem t79881_ok : checkTreeNode 12 85 11 [1,2,0,9,0,7,4,0,5,8,6] [10] [] t79881 = true := by
  decide +kernel
def t79880 : CertTree := (.conflictDup 6 8 9 11)
theorem t79880_ok : checkTreeNode 12 85 11 [1,2,0,9,7,0,4,10,5,8,6] [] [] t79880 = true := by
  decide +kernel
def t79879 : CertTree := (.conflictDup 5 7 9 11)
theorem t79879_ok : checkTreeNode 12 85 11 [1,2,0,9,7,10,4,0,5,8,6] [] [] t79879 = true := by
  decide +kernel
def t79878 : CertTree := (.conflictDup 2 4 8 11)
theorem t79878_ok : checkTreeNode 12 85 11 [1,2,10,9,7,0,4,0,5,8,6] [] [] t79878 = true := by
  decide +kernel
def t79877 : CertTree := (.dual 48 [(2,p 0x2e5a0e4c8314398834518828c2),(1,p 0x2e4a0e44731431882c418820c2),(2,p 0x2e420e447314318824418820c2),(3,p 0x1121071e318a1c318818c2),(1,p 0x8420318c)] [])
theorem t79877_ok : checkTreeNode 12 85 11 [1,2,0,9,7,0,4,0,5,8,6] [10] [] t79877 = true := by
  decide +kernel
def t79876 : CertTree := (.conflictDup 4 7 7 10)
theorem t79876_ok : checkTreeNode 12 85 11 [1,2,0,0,9,8,4,10,5,6,7] [] [] t79876 = true := by
  decide +kernel
def t79875 : CertTree := (.advance 8 10 t117918)
theorem t79875_ok : checkTreeNode 12 85 11 [1,2,0,10,9,8,4,0,5,6,7] [] [] t79875 = true := by
  dsimp only [t79875, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t117918_ok]
  decide +kernel
def t79874 : CertTree := (.conflictDup 0 3 9 11)
theorem t79874_ok : checkTreeNode 12 85 11 [1,2,10,0,9,8,4,0,5,6,7] [] [] t79874 = true := by
  decide +kernel
def t79873 : CertTree := (.dual 48 [(2,p 0x2e5a0e250610828f34518828c2),(1,p 0x17250710830d2c418820c2),(2,p 0x17210710830d24418820c2),(3,p 0x890838b1c318818c2),(1,p 0x84202108)] [])
theorem t79873_ok : checkTreeNode 12 85 11 [1,2,0,0,9,8,4,0,5,6,7] [10] [] t79873 = true := by
  decide +kernel
def t79872 : CertTree := (.dual 48 [(2,p 0x22394834518828c2),(1,p 0x1e31482c418820c2),(2,p 0x1e314824418820c2),(3,p 0x1a29481c318818c2),(1,p 0x294a)] [])
theorem t79872_ok : checkTreeNode 12 85 11 [1,2,0,9,0,8,4,10,5,6,7] [] [] t79872 = true := by
  decide +kernel
def t79871 : CertTree := (.conflictDup 4 6 8 11)
theorem t79871_ok : checkTreeNode 12 85 11 [1,2,0,9,10,8,4,0,5,6,7] [] [] t79871 = true := by
  decide +kernel
def t79870 : CertTree := (.conflictDup 0 3 9 11)
theorem t79870_ok : checkTreeNode 12 85 11 [1,2,10,9,0,8,4,0,5,6,7] [] [] t79870 = true := by
  decide +kernel
def t79869 : CertTree := (.dual 48 [(2,p 0x2e5a0e250622394834518828c2),(1,p 0x2e4a0e21061e31482c418820c2),(2,p 0x2e420e21061e314824418820c2),(3,p 0x1121071a29481c318818c2),(1,p 0x8420294a)] [])
theorem t79869_ok : checkTreeNode 12 85 11 [1,2,0,9,0,8,4,0,5,6,7] [10] [] t79869 = true := by
  decide +kernel
def t79868 : CertTree := (.dual 48 [(2,p 0x44f34518828c2),(1,p 0x3cd2c418820c2),(2,p 0x3cd24418820c2),(3,p 0x34b1c318818c2),(1,p 0x162108)] [])
theorem t79868_ok : checkTreeNode 12 85 11 [1,2,0,0,0,5,4,10,8,7,6] [] [] t79868 = true := by
  decide +kernel
def t79867 : CertTree := (.conflictDup 4 6 8 10)
theorem t79867_ok : checkTreeNode 12 85 11 [1,2,0,0,10,5,4,0,8,7,6] [] [] t79867 = true := by
  decide +kernel
def t79866 : CertTree := (.branch false t117914 [(2,t117915),(4,t117916),(7,t117917)])
theorem t79866_ok : checkTreeNode 12 85 11 [1,2,0,10,0,5,4,0,8,7,6] [] [] t79866 = true := by
  dsimp only [t79866, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t117914_ok,t117915_ok,t117916_ok,t117917_ok]
  decide +kernel
def t79865 : CertTree := (.conflictDup 0 3 9 11)
theorem t79865_ok : checkTreeNode 12 85 11 [1,2,10,0,0,5,4,0,8,7,6] [] [] t79865 = true := by
  decide +kernel
def t79864 : CertTree := (.dual 48 [(2,p 0x5cb41c4a0c44f34518828c2),(1,p 0x5c941c420c3cd2c418820c2),(2,p 0x5c841c420c3cd24418820c2),(3,p 0x22420e34b1c318818c2),(1,p 0x2108162108)] [])
theorem t79864_ok : checkTreeNode 12 85 11 [1,2,0,0,0,5,4,0,8,7,6] [10] [] t79864 = true := by
  decide +kernel
def t79863 : CertTree := (.conflictDup 6 8 9 11)
theorem t79863_ok : checkTreeNode 12 85 11 [1,2,0,0,0,5,4,10,7,8,6] [] [] t79863 = true := by
  decide +kernel
def t79862 : CertTree := (.conflictDup 4 6 8 10)
theorem t79862_ok : checkTreeNode 12 85 11 [1,2,0,0,10,5,4,0,7,8,6] [] [] t79862 = true := by
  decide +kernel
def t79861 : CertTree := (.dual 10002 [(833,p 0x2a4a0e25061e394824418820c2),(834,p 0x264a0e21061e394824418820c2)] [])
theorem t79861_ok : checkTreeNode 12 85 11 [1,2,0,10,0,5,4,0,7,8,6] [] [] t79861 = true := by
  decide +kernel
def t79860 : CertTree := (.dual 2 [(1,p 0x21081a2108),(1,p 0x84202108)] [])
theorem t79860_ok : checkTreeNode 12 85 11 [1,2,10,0,0,5,4,0,7,8,6] [] [] t79860 = true := by
  decide +kernel
def t79859 : CertTree := (.dual 48 [(2,p 0x5cb41c4a0c44f34518828c2),(1,p 0x5c941c420c3cd2c418820c2),(2,p 0x5c841c420c3cd24418820c2),(3,p 0x22420e34b1c318818c2),(1,p 0x2108162108)] [])
theorem t79859_ok : checkTreeNode 12 85 11 [1,2,0,0,0,5,4,0,7,8,6] [10] [] t79859 = true := by
  decide +kernel
def t44011 : CertTree := (.conflictDup 6 8 9 11)
theorem t44011_ok : checkTreeNode 12 85 10 [1,2,0,0,8,0,4,9,5,7,6] [] [] t44011 = true := by
  decide +kernel
def t44010 : CertTree := (.conflictDup 5 7 9 11)
theorem t44010_ok : checkTreeNode 12 85 10 [1,2,0,0,8,9,4,0,5,7,6] [] [] t44010 = true := by
  decide +kernel
def t44009 : CertTree := (.branch false t79893 [(2,t79894),(5,t79895),(7,t79896)])
theorem t44009_ok : checkTreeNode 12 85 10 [1,2,0,9,8,0,4,0,5,7,6] [] [] t44009 = true := by
  dsimp only [t44009, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t79893_ok,t79894_ok,t79895_ok,t79896_ok]
  decide +kernel
def t44008 : CertTree := (.conflictDup 0 3 8 10)
theorem t44008_ok : checkTreeNode 12 85 10 [1,2,9,0,8,0,4,0,5,7,6] [] [] t44008 = true := by
  decide +kernel
def t44007 : CertTree := (.dual 48 [(2,p 0x5cb41c990628f34518828c2),(1,p 0x5c941c88e628d2c418820c2),(2,p 0x5c841c88e628d24418820c2),(3,p 0x44841c78c628b1c318818c2),(1,p 0x1084063182108)] [])
theorem t44007_ok : checkTreeNode 12 85 10 [1,2,0,0,8,0,4,0,5,7,6] [9] [] t44007 = true := by
  decide +kernel
def t44006 : CertTree := (.conflictDup 6 8 9 11)
theorem t44006_ok : checkTreeNode 12 85 10 [1,2,0,8,0,0,4,9,5,7,6] [] [] t44006 = true := by
  decide +kernel
def t44005 : CertTree := (.conflictDup 5 7 9 11)
theorem t44005_ok : checkTreeNode 12 85 10 [1,2,0,8,0,9,4,0,5,7,6] [] [] t44005 = true := by
  decide +kernel
def t44004 : CertTree := (.branch false t79889 [(2,t79890),(5,t79891),(7,t79892)])
theorem t44004_ok : checkTreeNode 12 85 10 [1,2,0,8,9,0,4,0,5,7,6] [] [] t44004 = true := by
  dsimp only [t44004, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t79889_ok,t79890_ok,t79891_ok,t79892_ok]
  decide +kernel
def t44003 : CertTree := (.conflictDup 0 3 8 10)
theorem t44003_ok : checkTreeNode 12 85 10 [1,2,9,8,0,0,4,0,5,7,6] [] [] t44003 = true := by
  decide +kernel
def t44002 : CertTree := (.dual 48 [(2,p 0x5cb41c9a2394834518828c2),(1,p 0x5c941c89e31482c418820c2),(2,p 0x5c841c89e314824418820c2),(3,p 0x44841c79a29481c318818c2),(1,p 0x21081a294a)] [])
theorem t44002_ok : checkTreeNode 12 85 10 [1,2,0,8,0,0,4,0,5,7,6] [9] [] t44002 = true := by
  decide +kernel
def t44001 : CertTree := (.conflictDup 7 9 9 11)
theorem t44001_ok : checkTreeNode 12 85 10 [1,2,0,0,0,7,4,9,5,8,6] [] [] t44001 = true := by
  decide +kernel
def t44000 : CertTree := (.branch false t79885 [(2,t79886),(3,t79887),(7,t79888)])
theorem t44000_ok : checkTreeNode 12 85 10 [1,2,0,0,9,7,4,0,5,8,6] [] [] t44000 = true := by
  dsimp only [t44000, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t79885_ok,t79886_ok,t79887_ok,t79888_ok]
  decide +kernel
def t43999 : CertTree := (.branch false t79881 [(2,t79882),(4,t79883),(7,t79884)])
theorem t43999_ok : checkTreeNode 12 85 10 [1,2,0,9,0,7,4,0,5,8,6] [] [] t43999 = true := by
  dsimp only [t43999, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t79881_ok,t79882_ok,t79883_ok,t79884_ok]
  decide +kernel
def t43998 : CertTree := (.conflictDup 1 3 5 7)
theorem t43998_ok : checkTreeNode 12 85 10 [1,2,9,0,0,7,4,0,5,8,6] [] [] t43998 = true := by
  decide +kernel
def t43997 : CertTree := (.dual 48 [(2,p 0x5cb41c4a0c44f34518828c2),(1,p 0x5c941c420c3cd2c418820c2),(2,p 0x5c841c420c3cd24418820c2),(3,p 0x22420e34b1c318818c2),(1,p 0x2108162108)] [])
theorem t43997_ok : checkTreeNode 12 85 10 [1,2,0,0,0,7,4,0,5,8,6] [9] [] t43997 = true := by
  decide +kernel
def t43996 : CertTree := (.conflictDup 7 9 9 11)
theorem t43996_ok : checkTreeNode 12 85 10 [1,2,0,0,7,0,4,9,5,8,6] [] [] t43996 = true := by
  decide +kernel
def t43995 : CertTree := (.conflictDup 5 7 8 10)
theorem t43995_ok : checkTreeNode 12 85 10 [1,2,0,0,7,9,4,0,5,8,6] [] [] t43995 = true := by
  decide +kernel
def t43994 : CertTree := (.branch false t79877 [(2,t79878),(5,t79879),(7,t79880)])
theorem t43994_ok : checkTreeNode 12 85 10 [1,2,0,9,7,0,4,0,5,8,6] [] [] t43994 = true := by
  dsimp only [t43994, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t79877_ok,t79878_ok,t79879_ok,t79880_ok]
  decide +kernel
def t43993 : CertTree := (.dual 10001 [(1765,p 0x264a0e3c731458841842082102),(588,p 0x264a0e3c63142108),(588,p 0x1084073182108)] [])
theorem t43993_ok : checkTreeNode 12 85 10 [1,2,9,0,7,0,4,0,5,8,6] [] [] t43993 = true := by
  decide +kernel
def t43992 : CertTree := (.dual 48 [(2,p 0x5cb41c990628f34518828c2),(1,p 0x5c941c88e628d2c418820c2),(2,p 0x5c841c88e628d24418820c2),(3,p 0x44841c78c628b1c318818c2),(1,p 0x1084063182108)] [])
theorem t43992_ok : checkTreeNode 12 85 10 [1,2,0,0,7,0,4,0,5,8,6] [9] [] t43992 = true := by
  decide +kernel
def t43991 : CertTree := (.conflictDup 6 8 9 11)
theorem t43991_ok : checkTreeNode 12 85 10 [1,2,0,0,0,8,4,9,5,6,7] [] [] t43991 = true := by
  decide +kernel
def t43990 : CertTree := (.branch false t79873 [(2,t79874),(3,t79875),(7,t79876)])
theorem t43990_ok : checkTreeNode 12 85 10 [1,2,0,0,9,8,4,0,5,6,7] [] [] t43990 = true := by
  dsimp only [t43990, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t79873_ok,t79874_ok,t79875_ok,t79876_ok]
  decide +kernel
def t43989 : CertTree := (.branch false t79869 [(2,t79870),(4,t79871),(7,t79872)])
theorem t43989_ok : checkTreeNode 12 85 10 [1,2,0,9,0,8,4,0,5,6,7] [] [] t43989 = true := by
  dsimp only [t43989, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t79869_ok,t79870_ok,t79871_ok,t79872_ok]
  decide +kernel
def t43988 : CertTree := (.conflictDup 1 3 8 10)
theorem t43988_ok : checkTreeNode 12 85 10 [1,2,9,0,0,8,4,0,5,6,7] [] [] t43988 = true := by
  decide +kernel
def t43987 : CertTree := (.dual 48 [(2,p 0x5cb41c4a0c44f34518828c2),(1,p 0x5c941c420c3cd2c418820c2),(2,p 0x5c841c420c3cd24418820c2),(3,p 0x22420e34b1c318818c2),(1,p 0x2108162108)] [])
theorem t43987_ok : checkTreeNode 12 85 10 [1,2,0,0,0,8,4,0,5,6,7] [9] [] t43987 = true := by
  decide +kernel
def t43986 : CertTree := (.conflictDup 6 8 9 11)
theorem t43986_ok : checkTreeNode 12 85 10 [1,2,0,0,8,0,4,9,5,6,7] [] [] t43986 = true := by
  decide +kernel
def t43985 : CertTree := (.conflictDup 5 7 9 11)
theorem t43985_ok : checkTreeNode 12 85 10 [1,2,0,0,8,9,4,0,5,6,7] [] [] t43985 = true := by
  decide +kernel
def t43984 : CertTree := (.dual 9 [(1,p 0x2e520e4c731439882c518828c2)] [])
theorem t43984_ok : checkTreeNode 12 85 10 [1,2,0,9,8,0,4,0,5,6,7] [] [] t43984 = true := by
  decide +kernel
def t43983 : CertTree := (.conflictDup 1 3 8 10)
theorem t43983_ok : checkTreeNode 12 85 10 [1,2,9,0,8,0,4,0,5,6,7] [] [] t43983 = true := by
  decide +kernel
def t43982 : CertTree := (.dual 48 [(2,p 0x5cb41c990628f34518828c2),(1,p 0x5c941c88e628d2c418820c2),(2,p 0x5c841c88e628d24418820c2),(3,p 0x44841c78c628b1c318818c2),(1,p 0x1084063182108)] [])
theorem t43982_ok : checkTreeNode 12 85 10 [1,2,0,0,8,0,4,0,5,6,7] [9] [] t43982 = true := by
  decide +kernel
def t43981 : CertTree := (.branch false t79864 [(2,t79865),(3,t79866),(4,t79867),(7,t79868)])
theorem t43981_ok : checkTreeNode 12 85 10 [1,2,0,0,0,5,4,0,8,7,6] [] [] t43981 = true := by
  dsimp only [t43981, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t79864_ok,t79865_ok,t79866_ok,t79867_ok,t79868_ok]
  decide +kernel
def t43980 : CertTree := (.branch false t79859 [(2,t79860),(3,t79861),(4,t79862),(7,t79863)])
theorem t43980_ok : checkTreeNode 12 85 10 [1,2,0,0,0,5,4,0,7,8,6] [] [] t43980 = true := by
  dsimp only [t43980, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t79859_ok,t79860_ok,t79861_ok,t79862_ok,t79863_ok]
  decide +kernel
def t22244 : CertTree := (.conflictDup 7 9 9 11)
theorem t22244_ok : checkTreeNode 12 85 9 [1,2,0,0,0,0,4,8,5,7,6] [] [] t22244 = true := by
  decide +kernel
def t22243 : CertTree := (.conflictDup 5 7 8 10)
theorem t22243_ok : checkTreeNode 12 85 9 [1,2,0,0,0,8,4,0,5,7,6] [] [] t22243 = true := by
  decide +kernel
def t22242 : CertTree := (.branch false t44007 [(2,t44008),(3,t44009),(5,t44010),(7,t44011)])
theorem t22242_ok : checkTreeNode 12 85 9 [1,2,0,0,8,0,4,0,5,7,6] [] [] t22242 = true := by
  dsimp only [t22242, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t44007_ok,t44008_ok,t44009_ok,t44010_ok,t44011_ok]
  decide +kernel
def t22241 : CertTree := (.branch false t44002 [(2,t44003),(4,t44004),(5,t44005),(7,t44006)])
theorem t22241_ok : checkTreeNode 12 85 9 [1,2,0,8,0,0,4,0,5,7,6] [] [] t22241 = true := by
  dsimp only [t22241, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t44002_ok,t44003_ok,t44004_ok,t44005_ok,t44006_ok]
  decide +kernel
def t22240 : CertTree := (.dual 1 [(1,p 0x84206962108)] [])
theorem t22240_ok : checkTreeNode 12 85 9 [1,2,8,0,0,0,4,0,5,7,6] [] [] t22240 = true := by
  decide +kernel
def t22239 : CertTree := (.dual 48 [(2,p 0xb96839344f34518828c2),(1,p 0xb9283913cd2c418820c2),(2,p 0xb9083913cd24418820c2),(3,p 0x890838f34b1c318818c2),(1,p 0x84206962108)] [])
theorem t22239_ok : checkTreeNode 12 85 9 [1,2,0,0,0,0,4,0,5,7,6] [8] [] t22239 = true := by
  decide +kernel
def t22238 : CertTree := (.branch false t43997 [(2,t43998),(3,t43999),(4,t44000),(7,t44001)])
theorem t22238_ok : checkTreeNode 12 85 9 [1,2,0,0,0,7,4,0,5,8,6] [] [] t22238 = true := by
  dsimp only [t22238, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t43997_ok,t43998_ok,t43999_ok,t44000_ok,t44001_ok]
  decide +kernel
def t22237 : CertTree := (.dual 48 [(2,p 0xb96a48b5205a8e44f34518828c2),(1,p 0x5cb5245a903cd2c418820c2),(2,p 0x5cb5245a903cd24418820c2),(3,p 0x2e5a9234b1c318818c2),(1,p 0x2d4a162108)] [])
theorem t22237_ok : checkTreeNode 12 85 9 [1,2,0,0,0,7,4,8,5,0,6] [] [] t22237 = true := by
  decide +kernel
def t22236 : CertTree := (.dual 9999 [(238,p 0x172d492e5a0e2d061482913c718838c2),(238,p 0x172d492e5a0e29061282913c718838c2),(953,p 0x5cb524990838b1c318818c2)] [])
theorem t22236_ok : checkTreeNode 12 85 9 [1,2,0,0,8,7,4,0,5,0,6] [] [] t22236 = true := by
  decide +kernel
def t22235 : CertTree := (.dual 6 [(1,p 0x172d492a4a0e21061e394824418820c2)] [])
theorem t22235_ok : checkTreeNode 12 85 9 [1,2,0,8,0,7,4,0,5,0,6] [] [] t22235 = true := by
  decide +kernel
def t22234 : CertTree := (.conflictDup 0 3 5 7)
theorem t22234_ok : checkTreeNode 12 85 9 [1,2,8,0,0,7,4,0,5,0,6] [] [] t22234 = true := by
  decide +kernel
def t22233 : CertTree := (.dual 48 [(2,p 0x2e5a925cb41c4a0c44f34518828c2),(1,p 0x2e5a925c941c420c3cd2c418820c2),(2,p 0x2e5a925c841c420c3cd24418820c2),(3,p 0x172d4922420e34b1c318818c2),(1,p 0x5a942108162108)] [])
theorem t22233_ok : checkTreeNode 12 85 9 [1,2,0,0,0,7,4,0,5,0,6] [8] [] t22233 = true := by
  decide +kernel
def t22232 : CertTree := (.branch false t43992 [(2,t43993),(3,t43994),(5,t43995),(7,t43996)])
theorem t22232_ok : checkTreeNode 12 85 9 [1,2,0,0,7,0,4,0,5,8,6] [] [] t22232 = true := by
  dsimp only [t22232, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t43992_ok,t43993_ok,t43994_ok,t43995_ok,t43996_ok]
  decide +kernel
def t22231 : CertTree := (.dual 48 [(2,p 0x172d4916a40b51c990628f34518828c2),(1,p 0xb96a48b52088e628d2c418820c2),(2,p 0xb96a48b52088e628d24418820c2),(3,p 0x5cb52478c628b1c318818c2),(1,p 0x16a5063182108)] [])
theorem t22231_ok : checkTreeNode 12 85 9 [1,2,0,0,7,0,4,8,5,0,6] [] [] t22231 = true := by
  decide +kernel
def t22230 : CertTree := (.dual 9999 [(238,p 0x172d492e5a0e2d061482913c718838c2),(238,p 0x172d492e5a0e29061282913c718838c2),(953,p 0x5cb524990838b1c318818c2)] [])
theorem t22230_ok : checkTreeNode 12 85 9 [1,2,0,0,7,8,4,0,5,0,6] [] [] t22230 = true := by
  decide +kernel
def t22229 : CertTree := (.dual 9999 [(833,p 0x172d492e520e4c831439882c518828c2),(278,p 0x172d492a4a0e44731439882c518828c2),(556,p 0xa528318c)] [])
theorem t22229_ok : checkTreeNode 12 85 9 [1,2,0,8,7,0,4,0,5,0,6] [] [] t22229 = true := by
  decide +kernel
def t22228 : CertTree := (.dual 10000 [(833,p 0x172d49264a0e3c731458a41842082102),(1667,p 0x5cb524992838f1cc5162106)] [])
theorem t22228_ok : checkTreeNode 12 85 9 [1,2,8,0,7,0,4,0,5,0,6] [] [] t22228 = true := by
  decide +kernel
def t22227 : CertTree := (.dual 48 [(2,p 0x2e5a925cb41c990628f34518828c2),(1,p 0x2e5a925c941c88e628d2c418820c2),(2,p 0x2e5a925c841c88e628d24418820c2),(3,p 0x2e5a9244841c78c628b1c318818c2),(1,p 0x2d4a1084063182108)] [])
theorem t22227_ok : checkTreeNode 12 85 9 [1,2,0,0,7,0,4,0,5,0,6] [8] [] t22227 = true := by
  decide +kernel
def t22226 : CertTree := (.conflictDup 7 9 9 11)
theorem t22226_ok : checkTreeNode 12 85 9 [1,2,0,0,0,0,4,8,5,6,7] [] [] t22226 = true := by
  decide +kernel
def t22225 : CertTree := (.branch false t43987 [(2,t43988),(3,t43989),(4,t43990),(7,t43991)])
theorem t22225_ok : checkTreeNode 12 85 9 [1,2,0,0,0,8,4,0,5,6,7] [] [] t22225 = true := by
  dsimp only [t22225, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t43987_ok,t43988_ok,t43989_ok,t43990_ok,t43991_ok]
  decide +kernel
def t22224 : CertTree := (.branch false t43982 [(2,t43983),(3,t43984),(5,t43985),(7,t43986)])
theorem t22224_ok : checkTreeNode 12 85 9 [1,2,0,0,8,0,4,0,5,6,7] [] [] t22224 = true := by
  dsimp only [t22224, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t43982_ok,t43983_ok,t43984_ok,t43985_ok,t43986_ok]
  decide +kernel
def t22223 : CertTree := (.dual 9 [(1,p 0x5ca41c99e39482c518828c2)] [])
theorem t22223_ok : checkTreeNode 12 85 9 [1,2,0,8,0,0,4,0,5,6,7] [] [] t22223 = true := by
  decide +kernel
def t22222 : CertTree := (.conflictDup 0 3 8 10)
theorem t22222_ok : checkTreeNode 12 85 9 [1,2,8,0,0,0,4,0,5,6,7] [] [] t22222 = true := by
  decide +kernel
def t22221 : CertTree := (.dual 48 [(2,p 0xb96839344f34518828c2),(1,p 0xb9283913cd2c418820c2),(2,p 0xb9083913cd24418820c2),(3,p 0x890838f34b1c318818c2),(1,p 0x84206962108)] [])
theorem t22221_ok : checkTreeNode 12 85 9 [1,2,0,0,0,0,4,0,5,6,7] [8] [] t22221 = true := by
  decide +kernel
def t22220 : CertTree := (.advance 5 7 t43981)
theorem t22220_ok : checkTreeNode 12 85 9 [1,2,0,0,0,5,4,0,8,7,6] [] [] t22220 = true := by
  dsimp only [t22220, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t43981_ok]
  decide +kernel
def t22219 : CertTree := (.dual 6 [(1,p 0x5ca4a04a4e44d24418820c2)] [])
theorem t22219_ok : checkTreeNode 12 85 9 [1,2,0,0,0,5,4,8,0,7,6] [] [] t22219 = true := by
  decide +kernel
def t22218 : CertTree := (.conflictDup 4 6 9 11)
theorem t22218_ok : checkTreeNode 12 85 9 [1,2,0,0,8,5,4,0,0,7,6] [] [] t22218 = true := by
  decide +kernel
def t22217 : CertTree := (.dual 6 [(1,p 0xbaa4a0e21061e394824418820c2)] [])
theorem t22217_ok : checkTreeNode 12 85 9 [1,2,0,8,0,5,4,0,0,7,6] [] [] t22217 = true := by
  decide +kernel
def t22216 : CertTree := (.dual 20 [(1,p 0x5d321071e58a41842082102),(4,p 0x1744841c6922106),(2,p 0x1544841c5922106),(2,p 0x2108162108),(3,p 0x8420294a)] [])
theorem t22216_ok : checkTreeNode 12 85 9 [1,2,8,0,0,5,4,0,0,7,6] [] [] t22216 = true := by
  decide +kernel
def t22215 : CertTree := (.dual 48 [(2,p 0x175cb41c4a0c44f34518828c2),(1,p 0x175c941c420c3cd2c418820c2),(2,p 0x175c841c420c3cd24418820c2),(3,p 0xba2420e34b1c318818c2),(1,p 0x2108162108)] [])
theorem t22215_ok : checkTreeNode 12 85 9 [1,2,0,0,0,5,4,0,0,7,6] [8] [] t22215 = true := by
  decide +kernel
def t22214 : CertTree := (.advance 5 7 t43980)
theorem t22214_ok : checkTreeNode 12 85 9 [1,2,0,0,0,5,4,0,7,8,6] [] [] t22214 = true := by
  dsimp only [t22214, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t43980_ok]
  decide +kernel
def t22213 : CertTree := (.dual 48 [(2,p 0xb96a48b5205a8e44f34518828c2),(1,p 0x5cb5245a903cd2c418820c2),(2,p 0x5cb5245a903cd24418820c2),(3,p 0x2e5a9234b1c318818c2),(1,p 0x2d4a162108)] [])
theorem t22213_ok : checkTreeNode 12 85 9 [1,2,0,0,0,5,4,8,7,0,6] [] [] t22213 = true := by
  decide +kernel
def t22212 : CertTree := (.dual 9999 [(476,p 0x172d492e5a0e2d061482913c718838c2),(476,p 0x5cb524990838b1c318818c2),(477,p 0x5cb524890838b1c318818c2)] [])
theorem t22212_ok : checkTreeNode 12 85 9 [1,2,0,0,8,5,4,0,7,0,6] [] [] t22212 = true := by
  decide +kernel
def t22211 : CertTree := (.dual 6 [(1,p 0x172d492a4a0e21061e394824418820c2)] [])
theorem t22211_ok : checkTreeNode 12 85 9 [1,2,0,8,0,5,4,0,7,0,6] [] [] t22211 = true := by
  decide +kernel
def t22210 : CertTree := (.dual 9997 [(408,p 0x172d492e5a0e2d062678e41872083102),(408,p 0x172d492e4a0e25061e68841842082102),(204,p 0x172d4926420e21061e68841842082102),(204,p 0x2e5a9221081a2108),(1837,p 0x5294)] [])
theorem t22210_ok : checkTreeNode 12 85 9 [1,2,8,0,0,5,4,0,7,0,6] [] [] t22210 = true := by
  decide +kernel
def t22209 : CertTree := (.dual 48 [(2,p 0x2e5a925cb41c4a0c44f34518828c2),(1,p 0x2e5a925c941c420c3cd2c418820c2),(2,p 0x2e5a925c841c420c3cd24418820c2),(3,p 0x172d4922420e34b1c318818c2),(1,p 0x5a942108162108)] [])
theorem t22209_ok : checkTreeNode 12 85 9 [1,2,0,0,0,5,4,0,7,0,6] [8] [] t22209 = true := by
  decide +kernel
def t10755 : CertTree := (.branch false t22239 [(2,t22240),(3,t22241),(4,t22242),(5,t22243),(7,t22244)])
theorem t10755_ok : checkTreeNode 12 85 8 [1,2,0,0,0,0,4,0,5,7,6] [] [] t10755 = true := by
  dsimp only [t10755, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t22239_ok,t22240_ok,t22241_ok,t22242_ok,t22243_ok,t22244_ok]
  decide +kernel
def t10754 : CertTree := (.dual 48 [(2,p 0x2e5a922d4816a39344f34518828c2),(1,p 0x172d4916a4113cd2c418820c2),(2,p 0x172d4916a4113cd24418820c2),(3,p 0xb96a48f34b1c318818c2),(1,p 0xb5286962108)] [])
theorem t10754_ok : checkTreeNode 12 85 8 [1,2,0,0,0,0,4,7,5,0,6] [] [] t10754 = true := by
  decide +kernel
def t10753 : CertTree := (.branch false t22233 [(2,t22234),(3,t22235),(4,t22236),(7,t22237),(9,t22238)])
theorem t10753_ok : checkTreeNode 12 85 8 [1,2,0,0,0,7,4,0,5,0,6] [] [] t10753 = true := by
  dsimp only [t10753, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t22233_ok,t22234_ok,t22235_ok,t22236_ok,t22237_ok,t22238_ok]
  decide +kernel
def t10752 : CertTree := (.branch false t22227 [(2,t22228),(3,t22229),(5,t22230),(7,t22231),(9,t22232)])
theorem t10752_ok : checkTreeNode 12 85 8 [1,2,0,0,7,0,4,0,5,0,6] [] [] t10752 = true := by
  dsimp only [t10752, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t22227_ok,t22228_ok,t22229_ok,t22230_ok,t22231_ok,t22232_ok]
  decide +kernel
def t10751 : CertTree := (.dual 9 [(1,p 0x2e5a925ca41c99e39482c518828c2),(1,p 0xa528318c)] [])
theorem t10751_ok : checkTreeNode 12 85 8 [1,2,0,7,0,0,4,0,5,0,6] [] [] t10751 = true := by
  decide +kernel
def t10750 : CertTree := (.dual 10000 [(1951,p 0x2e5a924c941c79e58841842082102),(244,p 0x2e52924c941c79a2108),(244,p 0xb94a49325071e314a),(244,p 0x2e529221081e294a)] [])
theorem t10750_ok : checkTreeNode 12 85 8 [1,2,7,0,0,0,4,0,5,0,6] [] [] t10750 = true := by
  decide +kernel
def t10749 : CertTree := (.dual 48 [(2,p 0x5cb524b96839344f34518828c2),(1,p 0x5cb524b9283913cd2c418820c2),(2,p 0x5cb524b9083913cd24418820c2),(3,p 0x5cb524890838f34b1c318818c2),(1,p 0x16a5084206962108)] [])
theorem t10749_ok : checkTreeNode 12 85 8 [1,2,0,0,0,0,4,0,5,0,6] [7] [] t10749 = true := by
  decide +kernel
def t10748 : CertTree := (.branch false t22221 [(2,t22222),(3,t22223),(4,t22224),(5,t22225),(7,t22226)])
theorem t10748_ok : checkTreeNode 12 85 8 [1,2,0,0,0,0,4,0,5,6,7] [] [] t10748 = true := by
  dsimp only [t10748, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t22221_ok,t22222_ok,t22223_ok,t22224_ok,t22225_ok,t22226_ok]
  decide +kernel
def t10747 : CertTree := (.conflictDup 6 8 8 10)
theorem t10747_ok : checkTreeNode 12 85 8 [1,2,0,0,0,0,4,7,5,6,0] [] [] t10747 = true := by
  decide +kernel
def t10746 : CertTree := (.conflictDup 5 7 8 10)
theorem t10746_ok : checkTreeNode 12 85 8 [1,2,0,0,0,7,4,0,5,6,0] [] [] t10746 = true := by
  decide +kernel
def t10745 : CertTree := (.dual 9999 [(833,p 0x5cb5a85ad25ca41c990628f2c518828c2),(834,p 0x5cb5a85ad244841c78c628b1c318818c2)] [])
theorem t10745_ok : checkTreeNode 12 85 8 [1,2,0,0,7,0,4,0,5,6,0] [] [] t10745 = true := by
  decide +kernel
def t10744 : CertTree := (.dual 8 [(1,p 0x5cb5a85ad25ca41c89e39482c518820c2),(1,p 0xb5ac318c),(3,p 0x5ad6)] [])
theorem t10744_ok : checkTreeNode 12 85 8 [1,2,0,7,0,0,4,0,5,6,0] [] [] t10744 = true := by
  decide +kernel
def t10743 : CertTree := (.dual 10000 [(64,p 0x5cb5a85ad25c941c89e68c41852082902),(1019,p 0x5cb5a85ad25c941c89e68a41842082102),(63,p 0x5cb5a85ad24c941c89e68a41842082102),(128,p 0x5cb5a85ad24c841c89e58841842082102),(382,p 0x5cb5a85ad244841c79a2908),(382,p 0xb96b50842069a2108),(64,p 0x5ad621081a314a),(382,p 0x5ad621081a294a),(2739,p 0x5ad6)] [])
theorem t10743_ok : checkTreeNode 12 85 8 [1,2,7,0,0,0,4,0,5,6,0] [] [] t10743 = true := by
  decide +kernel
def t10742 : CertTree := (.dual 48 [(2,p 0xb96b50b5a4b96839344f34518828c2),(1,p 0xb96b50b5a4b9283913cd2c418820c2),(2,p 0xb96b50b5a4b9083913cd24418820c2),(3,p 0xb96b50b5a4890838f34b1c318818c2),(1,p 0xb96b5084206962108),(15,p 0x5ad6)] [])
theorem t10742_ok : checkTreeNode 12 85 8 [1,2,0,0,0,0,4,0,5,6,0] [7] [] t10742 = true := by
  decide +kernel
def t10741 : CertTree := (.branch false t22215 [(2,t22216),(3,t22217),(4,t22218),(7,t22219),(8,t22220)])
theorem t10741_ok : checkTreeNode 12 85 8 [1,2,0,0,0,5,4,0,0,7,6] [] [] t10741 = true := by
  dsimp only [t10741, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t22215_ok,t22216_ok,t22217_ok,t22218_ok,t22219_ok,t22220_ok]
  decide +kernel
def t10740 : CertTree := (.branch false t22209 [(2,t22210),(3,t22211),(4,t22212),(7,t22213),(9,t22214)])
theorem t10740_ok : checkTreeNode 12 85 8 [1,2,0,0,0,5,4,0,7,0,6] [] [] t10740 = true := by
  dsimp only [t10740, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t22209_ok,t22210_ok,t22211_ok,t22212_ok,t22213_ok,t22214_ok]
  decide +kernel
def t10739 : CertTree := (.dual 9998 [(172,p 0x2eb96940b49c5a4c4d13c618830c2),(1035,p 0x2eb94940949c4a4c44d24418820c2),(517,p 0x2e4a523491c318818c2),(690,p 0xa5282108)] [])
theorem t10739_ok : checkTreeNode 12 85 8 [1,2,0,0,0,5,4,7,0,0,6] [] [] t10739 = true := by
  decide +kernel
def t10738 : CertTree := (.dual 9999 [(476,p 0x2ebae5a0e2d061482913c718838c2),(476,p 0xbae990838b1c318818c2),(477,p 0xbae890838b1c318818c2)] [])
theorem t10738_ok : checkTreeNode 12 85 8 [1,2,0,0,7,5,4,0,0,0,6] [] [] t10738 = true := by
  decide +kernel
def t10737 : CertTree := (.dual 10003 [(556,p 0x2ebae4a0e25061e394824418820c2),(1111,p 0x2eba64a0e21061e394824418820c2),(2222,p 0x5294)] [])
theorem t10737_ok : checkTreeNode 12 85 8 [1,2,0,7,0,5,4,0,0,0,6] [] [] t10737 = true := by
  decide +kernel
def t10736 : CertTree := (.conflictDup 1 3 5 7)
theorem t10736_ok : checkTreeNode 12 85 8 [1,2,7,0,0,5,4,0,0,0,6] [] [] t10736 = true := by
  decide +kernel
def t10735 : CertTree := (.dual 48 [(2,p 0x5d75cb41c4a0c44f34518828c2),(1,p 0x5d75c941c420c3cd2c418820c2),(2,p 0x5d75c841c420c3cd24418820c2),(3,p 0x2eba2420e34b1c318818c2),(1,p 0x5a942108162108)] [])
theorem t10735_ok : checkTreeNode 12 85 8 [1,2,0,0,0,5,4,0,0,0,6] [7] [] t10735 = true := by
  decide +kernel
def t4403 : CertTree := (.branch false t10749 [(2,t10750),(3,t10751),(4,t10752),(5,t10753),(7,t10754),(9,t10755)])
theorem t4403_ok : checkTreeNode 12 85 7 [1,2,0,0,0,0,4,0,5,0,6] [] [] t4403 = true := by
  dsimp only [t4403, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t10749_ok,t10750_ok,t10751_ok,t10752_ok,t10753_ok,t10754_ok,t10755_ok]
  decide +kernel
def t4402 : CertTree := (.branch false t10742 [(2,t10743),(3,t10744),(4,t10745),(5,t10746),(7,t10747),(10,t10748)])
theorem t4402_ok : checkTreeNode 12 85 7 [1,2,0,0,0,0,4,0,5,6,0] [] [] t4402 = true := by
  dsimp only [t4402, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t10742_ok,t10743_ok,t10744_ok,t10745_ok,t10746_ok,t10747_ok,t10748_ok]
  decide +kernel
def t4401 : CertTree := (.dual 48 [(2,p 0xbae5a922d4816a39344f34518828c2),(1,p 0x5d72d4916a4113cd2c418820c2),(2,p 0x5d72d4916a4113cd24418820c2),(3,p 0x2eb96a48f34b1c318818c2),(1,p 0x5cb5286962108),(15,p 0x5ad6)] [])
theorem t4401_ok : checkTreeNode 12 85 7 [1,2,0,0,0,0,4,6,5,0,0] [] [] t4401 = true := by
  decide +kernel
def t4400 : CertTree := (.dual 10000 [(294,p 0xbae5a925cb41c5a0c4d13c718838c2),(784,p 0xbae5a9254941c420c3cd24418820c2),(197,p 0xbae5a924c841c420c3c91c318818c2),(98,p 0x175ca52442103491c318818c2),(2058,p 0x2e5294)] [])
theorem t4400_ok : checkTreeNode 12 85 7 [1,2,0,0,0,6,4,0,5,0,0] [] [] t4400 = true := by
  decide +kernel
def t4399 : CertTree := (.dual 10000 [(714,p 0xbae5a925cb41c990628f34518828c2),(715,p 0xbae5a924c841c78e628b24318818c2),(1428,p 0x2e5294)] [])
theorem t4399_ok : checkTreeNode 12 85 7 [1,2,0,0,6,0,4,0,5,0,0] [] [] t4399 = true := by
  decide +kernel
def t4398 : CertTree := (.dual 8 [(1,p 0xbae5a925ca41c89e39482c518820c2),(1,p 0x5ca528318c),(3,p 0x5ad6)] [])
theorem t4398_ok : checkTreeNode 12 85 7 [1,2,0,6,0,0,4,0,5,0,0] [] [] t4398 = true := by
  decide +kernel
def t4397 : CertTree := (.dual 10004 [(313,p 0xbae5a9254a41c99e58841842082102),(1562,p 0xbae5a924c941c79e58841842082102),(313,p 0xbae5a924c941c79e2108),(312,p 0x1754a5247962108)] [])
theorem t4397_ok : checkTreeNode 12 85 7 [1,2,6,0,0,0,4,0,5,0,0] [] [] t4397 = true := by
  decide +kernel
def t4396 : CertTree := (.dual 48 [(2,p 0x175cb524b96839344f34518828c2),(1,p 0x175cb524b9283913cd2c418820c2),(2,p 0x175cb524b9083913cd24418820c2),(3,p 0x175cb524890838f34b1c318818c2),(1,p 0xb96a5084206962108),(15,p 0x5ad6)] [])
theorem t4396_ok : checkTreeNode 12 85 7 [1,2,0,0,0,0,4,0,5,0,0] [6] [] t4396 = true := by
  decide +kernel
def t4395 : CertTree := (.branch false t10735 [(2,t10736),(3,t10737),(4,t10738),(7,t10739),(8,t10740),(9,t10741)])
theorem t4395_ok : checkTreeNode 12 85 7 [1,2,0,0,0,5,4,0,0,0,6] [] [] t4395 = true := by
  dsimp only [t4395, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t10735_ok,t10736_ok,t10737_ok,t10738_ok,t10739_ok,t10740_ok,t10741_ok]
  decide +kernel
def t4394 : CertTree := (.dual 10000 [(294,p 0xb96b5175cb41c5a0c4d13c718838c2),(784,p 0xb96b51754941c420c3cd24418820c2),(197,p 0xb96b5174c841c420c3c91c318818c2),(98,p 0x172d6a2a42103491c318818c2),(490,p 0xb5ac4a52),(1568,p 0x5ad6)] [])
theorem t4394_ok : checkTreeNode 12 85 7 [1,2,0,0,0,5,4,0,0,6,0] [] [] t4394 = true := by
  decide +kernel
def t4393 : CertTree := (.dual 10000 [(294,p 0xbae5a925cb41c5a0c4d13c718838c2),(784,p 0xbae5a9254941c420c3cd24418820c2),(197,p 0xbae5a924c841c420c3c91c318818c2),(98,p 0x175ca52442103491c318818c2),(2058,p 0x2e5294)] [])
theorem t4393_ok : checkTreeNode 12 85 7 [1,2,0,0,0,5,4,0,6,0,0] [] [] t4393 = true := by
  decide +kernel
def t4392 : CertTree := (.dual 9999 [(435,p 0xbaeb96940a49c4a4c44d34618828c2),(869,p 0x5d75cb4a04a4e44d24418820c2),(1739,p 0x2e5294)] [])
theorem t4392_ok : checkTreeNode 12 85 7 [1,2,0,0,0,5,4,6,0,0,0] [] [] t4392 = true := by
  decide +kernel
def t4391 : CertTree := (.dual 10000 [(294,p 0xbaebae5a0e2d061282913c718838c2),(784,p 0x5d75d5250710830d24418820c2),(197,p 0x5d75d321071083091c318818c2),(98,p 0xbaea9084091c318818c2),(490,p 0xbaa4a52),(1568,p 0x2e5294)] [])
theorem t4391_ok : checkTreeNode 12 85 7 [1,2,0,0,6,5,4,0,0,0,0] [] [] t4391 = true := by
  decide +kernel
def t4390 : CertTree := (.dual 10000 [(294,p 0xbaebae5a0e2d062641483c718838c2),(784,p 0xbaebaa4a0e21061e314824418820c2),(197,p 0x2ebae9908388418394a1c318818c2),(98,p 0x5d7548420314a1c318818c2),(490,p 0xbaa4a52),(1568,p 0x2e5294)] [])
theorem t4390_ok : checkTreeNode 12 85 7 [1,2,0,6,0,5,4,0,0,0,0] [] [] t4390 = true := by
  decide +kernel
def t4389 : CertTree := (.conflictDup 0 3 5 7)
theorem t4389_ok : checkTreeNode 12 85 7 [1,2,6,0,0,5,4,0,0,0,0] [] [] t4389 = true := by
  decide +kernel
def t4388 : CertTree := (.dual 48 [(2,p 0x175d75cb41c4a0c44f34518828c2),(1,p 0x175d75c941c420c3cd2c418820c2),(2,p 0x175d75c841c420c3cd24418820c2),(3,p 0xbaeba2420e34b1c318818c2),(1,p 0x2e5a942108162108),(15,p 0x5ad6)] [])
theorem t4388_ok : checkTreeNode 12 85 7 [1,2,0,0,0,5,4,0,0,0,0] [6] [] t4388 = true := by
  decide +kernel
def t1535 : CertTree := (.branch false t4396 [(2,t4397),(3,t4398),(4,t4399),(5,t4400),(7,t4401),(9,t4402),(10,t4403)])
theorem t1535_ok : checkTreeNode 12 85 6 [1,2,0,0,0,0,4,0,5,0,0] [] [] t1535 = true := by
  dsimp only [t1535, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t4396_ok,t4397_ok,t4398_ok,t4399_ok,t4400_ok,t4401_ok,t4402_ok,t4403_ok]
  decide +kernel
def t1534 : CertTree := (.dual 9999 [(952,p 0x175d72d2816939344f2c518828c2),(477,p 0x2eb9294912c91c318818c2),(1428,p 0x2e5294)] [])
theorem t1534_ok : checkTreeNode 12 85 6 [1,2,0,0,0,0,4,5,0,0,0] [] [] t1534 = true := by
  decide +kernel
def t1533 : CertTree := (.branch false t4388 [(2,t4389),(3,t4390),(4,t4391),(7,t4392),(8,t4393),(9,t4394),(10,t4395)])
theorem t1533_ok : checkTreeNode 12 85 6 [1,2,0,0,0,5,4,0,0,0,0] [] [] t1533 = true := by
  dsimp only [t1533, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t4388_ok,t4389_ok,t4390_ok,t4391_ok,t4392_ok,t4393_ok,t4394_ok,t4395_ok]
  decide +kernel
end Pure12L85
