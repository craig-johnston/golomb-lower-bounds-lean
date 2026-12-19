import Pure12L85C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000

namespace Pure12L85
open LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge
open LeapsInBounds.Golomb
def t160277 : CertTree := (.conflictDup 3 6 8 10)
theorem t160277_ok : checkTreeNode 12 85 13 [1,5,0,2,9,8,0,4,12,7,3] [] [] t160277 = true := by
  decide +kernel
def t160276 : CertTree := (.dual 10 [(1,p 0xb96940b49c4a4c34518828c2)] [])
theorem t160276_ok : checkTreeNode 12 85 13 [1,5,0,2,9,8,12,4,0,7,3] [] [] t160276 = true := by
  decide +kernel
def t160275 : CertTree := (.conflictDup 1 3 4 6)
theorem t160275_ok : checkTreeNode 12 85 13 [1,5,12,2,9,8,0,4,0,7,3] [] [] t160275 = true := by
  decide +kernel
def t160274 : CertTree := (.dual 48 [(2,p 0x5cb4a0b92730839439c834518828c2),(1,p 0x2e5a504c839839ca2c418820c2),(2,p 0x2e5a5044839839ca24418820c2),(3,p 0x2d292239cc1c318818c2),(1,p 0x39ce)] [])
theorem t160274_ok : checkTreeNode 12 85 13 [1,5,0,2,9,8,0,4,0,7,3] [12] [] t160274 = true := by
  decide +kernel
def t121899 : CertTree := (.conflictDup 5 7 8 10)
theorem t121899_ok : checkTreeNode 12 85 12 [1,7,0,2,0,5,11,4,10,6,3] [] [] t121899 = true := by
  decide +kernel
def t121898 : CertTree := (.conflictDup 4 6 8 10)
theorem t121898_ok : checkTreeNode 12 85 12 [1,7,0,2,11,5,0,4,10,6,3] [] [] t121898 = true := by
  decide +kernel
def t121897 : CertTree := (.conflictDup 0 3 8 11)
theorem t121897_ok : checkTreeNode 12 85 12 [1,7,11,2,0,5,0,4,10,6,3] [] [] t121897 = true := by
  decide +kernel
def t121896 : CertTree := (.dual 48 [(2,p 0x1724e622394834518828c2),(1,p 0x1320e61e31482c418820c2),(2,p 0x1120e61e314824418820c2),(3,p 0x111ce61a29481c318818c2),(1,p 0x739c294a)] [])
theorem t121896_ok : checkTreeNode 12 85 12 [1,7,0,2,0,5,0,4,10,6,3] [11] [] t121896 = true := by
  decide +kernel
def t121895 : CertTree := (.conflictDup 5 7 7 9)
theorem t121895_ok : checkTreeNode 12 85 12 [1,7,0,2,0,5,10,4,11,6,3] [] [] t121895 = true := by
  decide +kernel
def t121894 : CertTree := (.dual 10002 [(385,p 0xb96940b49c4a4c34518828c2),(769,p 0x5cb4a04a4e2c518820c2),(769,p 0x4a52)] [])
theorem t121894_ok : checkTreeNode 12 85 12 [1,7,0,2,11,5,10,4,0,6,3] [] [] t121894 = true := by
  decide +kernel
def t121893 : CertTree := (.conflictDup 0 3 5 8)
theorem t121893_ok : checkTreeNode 12 85 12 [1,7,11,2,0,5,10,4,0,6,3] [] [] t121893 = true := by
  decide +kernel
def t121892 : CertTree := (.dual 48 [(2,p 0x5cb4a05a4e252622394834518828c2),(1,p 0x2e5a5025271e31482c418820c2),(2,p 0x172d281e314824418820c2),(3,p 0x2d291a29481c318818c2),(1,p 0x294a)] [])
theorem t121892_ok : checkTreeNode 12 85 12 [1,7,0,2,0,5,10,4,0,6,3] [11] [] t121892 = true := by
  decide +kernel
def t121891 : CertTree := (.conflictDup 3 6 8 10)
theorem t121891_ok : checkTreeNode 12 85 12 [1,7,0,2,10,5,0,4,11,6,3] [] [] t121891 = true := by
  decide +kernel
def t121890 : CertTree := (.conflictDup 4 6 6 8)
theorem t121890_ok : checkTreeNode 12 85 12 [1,7,0,2,10,5,11,4,0,6,3] [] [] t121890 = true := by
  decide +kernel
def t121889 : CertTree := (.dual 48 [(2,p 0x5cb4a0b92730839439c8),(1,p 0x2e5a504c839839ca),(2,p 0x2e5a5044839839ca),(3,p 0x2d292239cc),(1,p 0x39ce)] [])
theorem t121889_ok : checkTreeNode 12 85 12 [1,7,11,2,10,5,0,4,0,6,3] [] [] t121889 = true := by
  decide +kernel
def t121888 : CertTree := (.dual 48 [(2,p 0x5cb4a0b92730839439c834518828c2),(1,p 0x2e5a504c839839ca2c418820c2),(2,p 0x2e5a5044839839ca24418820c2),(3,p 0x2d292239cc1c318818c2),(1,p 0x39ce)] [])
theorem t121888_ok : checkTreeNode 12 85 12 [1,7,0,2,10,5,0,4,0,6,3] [11] [] t121888 = true := by
  decide +kernel
def t121887 : CertTree := (.conflictDup 5 8 8 11)
theorem t121887_ok : checkTreeNode 12 85 12 [1,5,0,2,0,9,8,4,11,7,3] [] [] t121887 = true := by
  decide +kernel
def t121886 : CertTree := (.dual 9 [(1,p 0x5cb4a05a4e2c518828c2)] [])
theorem t121886_ok : checkTreeNode 12 85 12 [1,5,0,2,11,9,8,4,0,7,3] [] [] t121886 = true := by
  decide +kernel
def t121885 : CertTree := (.conflictDup 0 3 5 7)
theorem t121885_ok : checkTreeNode 12 85 12 [1,5,11,2,0,9,8,4,0,7,3] [] [] t121885 = true := by
  decide +kernel
def t121884 : CertTree := (.dual 48 [(2,p 0x5cb4a05a4e252622394834518828c2),(1,p 0x2e5a5025271e31482c418820c2),(2,p 0x172d281e314824418820c2),(3,p 0x2d291a29481c318818c2),(1,p 0x294a)] [])
theorem t121884_ok : checkTreeNode 12 85 12 [1,5,0,2,0,9,8,4,0,7,3] [11] [] t121884 = true := by
  decide +kernel
def t121883 : CertTree := (.conflictDup 5 7 8 11)
theorem t121883_ok : checkTreeNode 12 85 12 [1,5,0,2,0,8,11,4,9,7,3] [] [] t121883 = true := by
  decide +kernel
def t121882 : CertTree := (.conflictDup 4 6 8 11)
theorem t121882_ok : checkTreeNode 12 85 12 [1,5,0,2,11,8,0,4,9,7,3] [] [] t121882 = true := by
  decide +kernel
def t121881 : CertTree := (.conflictDup 0 4 8 11)
theorem t121881_ok : checkTreeNode 12 85 12 [1,5,11,2,0,8,0,4,9,7,3] [] [] t121881 = true := by
  decide +kernel
def t121880 : CertTree := (.dual 48 [(2,p 0x1724e622394834518828c2),(1,p 0x1320e61e31482c418820c2),(2,p 0x1120e61e314824418820c2),(3,p 0x111ce61a29481c318818c2),(1,p 0x739c294a)] [])
theorem t121880_ok : checkTreeNode 12 85 12 [1,5,0,2,0,8,0,4,9,7,3] [11] [] t121880 = true := by
  decide +kernel
def t121879 : CertTree := (.conflictDup 5 8 8 11)
theorem t121879_ok : checkTreeNode 12 85 12 [1,5,0,2,0,8,9,4,11,7,3] [] [] t121879 = true := by
  decide +kernel
def t121878 : CertTree := (.conflictDup 3 5 6 8)
theorem t121878_ok : checkTreeNode 12 85 12 [1,5,0,2,11,8,9,4,0,7,3] [] [] t121878 = true := by
  decide +kernel
def t121877 : CertTree := (.conflictDup 2 4 6 8)
theorem t121877_ok : checkTreeNode 12 85 12 [1,5,11,2,0,8,9,4,0,7,3] [] [] t121877 = true := by
  decide +kernel
def t121876 : CertTree := (.dual 48 [(2,p 0x5cb4a05a4e252622394834518828c2),(1,p 0x2e5a5025271e31482c418820c2),(2,p 0x172d281e314824418820c2),(3,p 0x2d291a29481c318818c2),(1,p 0x294a)] [])
theorem t121876_ok : checkTreeNode 12 85 12 [1,5,0,2,0,8,9,4,0,7,3] [11] [] t121876 = true := by
  decide +kernel
def t121875 : CertTree := (.branch false t160274 [(2,t160275),(6,t160276),(8,t160277)])
theorem t121875_ok : checkTreeNode 12 85 12 [1,5,0,2,9,8,0,4,0,7,3] [] [] t121875 = true := by
  dsimp only [t121875, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t160274_ok,t160275_ok,t160276_ok,t160277_ok]
  decide +kernel
def t84918 : CertTree := (.branch false t121896 [(2,t121897),(4,t121898),(6,t121899)])
theorem t84918_ok : checkTreeNode 12 85 11 [1,7,0,2,0,5,0,4,10,6,3] [] [] t84918 = true := by
  dsimp only [t84918, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t121896_ok,t121897_ok,t121898_ok,t121899_ok]
  decide +kernel
def t84917 : CertTree := (.branch false t121892 [(2,t121893),(4,t121894),(8,t121895)])
theorem t84917_ok : checkTreeNode 12 85 11 [1,7,0,2,0,5,10,4,0,6,3] [] [] t84917 = true := by
  dsimp only [t84917, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t121892_ok,t121893_ok,t121894_ok,t121895_ok]
  decide +kernel
def t84916 : CertTree := (.branch false t121888 [(2,t121889),(6,t121890),(8,t121891)])
theorem t84916_ok : checkTreeNode 12 85 11 [1,7,0,2,10,5,0,4,0,6,3] [] [] t84916 = true := by
  dsimp only [t84916, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t121888_ok,t121889_ok,t121890_ok,t121891_ok]
  decide +kernel
def t84915 : CertTree := (.dual 5 [(1,p 0x1729282241cc3462902946)] [])
theorem t84915_ok : checkTreeNode 12 85 11 [1,7,10,2,0,5,0,4,0,6,3] [] [] t84915 = true := by
  decide +kernel
def t84914 : CertTree := (.dual 48 [(2,p 0xb96941724e622394834518828c2),(1,p 0xb96941320e61e31482c418820c2),(2,p 0xb96941120e61e314824418820c2),(3,p 0x1694911ce61a29481c318818c2),(1,p 0x739c294a)] [])
theorem t84914_ok : checkTreeNode 12 85 11 [1,7,0,2,0,5,0,4,0,6,3] [10] [] t84914 = true := by
  decide +kernel
def t84913 : CertTree := (.dual 48 [(2,p 0x22394834518828c2),(1,p 0x1e31482c418820c2),(2,p 0x1e314824418820c2),(3,p 0x1a29481c318818c2),(1,p 0x294a)] [])
theorem t84913_ok : checkTreeNode 12 85 11 [1,6,0,2,0,5,10,4,9,8,3] [] [] t84913 = true := by
  decide +kernel
def t84912 : CertTree := (.conflictDup 3 6 8 10)
theorem t84912_ok : checkTreeNode 12 85 11 [1,6,0,2,10,5,0,4,9,8,3] [] [] t84912 = true := by
  decide +kernel
def t84911 : CertTree := (.conflictDup 0 3 8 10)
theorem t84911_ok : checkTreeNode 12 85 11 [1,6,10,2,0,5,0,4,9,8,3] [] [] t84911 = true := by
  decide +kernel
def t84910 : CertTree := (.dual 48 [(2,p 0x1724e622394834518828c2),(1,p 0x1320e61e31482c418820c2),(2,p 0x1120e61e314824418820c2),(3,p 0x111ce61a29481c318818c2),(1,p 0x739c294a)] [])
theorem t84910_ok : checkTreeNode 12 85 11 [1,6,0,2,0,5,0,4,9,8,3] [10] [] t84910 = true := by
  decide +kernel
def t84909 : CertTree := (.conflictDup 5 8 8 10)
theorem t84909_ok : checkTreeNode 12 85 11 [1,6,0,2,0,5,9,4,10,8,3] [] [] t84909 = true := by
  decide +kernel
def t84908 : CertTree := (.dual 10002 [(645,p 0xb96940b49c524c34518828c2),(323,p 0x5cb4a05a4e2c418820c2),(1290,p 0x18c6)] [])
theorem t84908_ok : checkTreeNode 12 85 11 [1,6,0,2,10,5,9,4,0,8,3] [] [] t84908 = true := by
  decide +kernel
def t84907 : CertTree := (.conflictDup 1 4 5 8)
theorem t84907_ok : checkTreeNode 12 85 11 [1,6,10,2,0,5,9,4,0,8,3] [] [] t84907 = true := by
  decide +kernel
def t84906 : CertTree := (.dual 48 [(2,p 0x5cb4a05a4e252622394834518828c2),(1,p 0x2e5a5025271e31482c418820c2),(2,p 0x172d281e314824418820c2),(3,p 0x2d291a29481c318818c2),(1,p 0x294a)] [])
theorem t84906_ok : checkTreeNode 12 85 11 [1,6,0,2,0,5,9,4,0,8,3] [10] [] t84906 = true := by
  decide +kernel
def t84905 : CertTree := (.branch false t121884 [(2,t121885),(4,t121886),(8,t121887)])
theorem t84905_ok : checkTreeNode 12 85 11 [1,5,0,2,0,9,8,4,0,7,3] [] [] t84905 = true := by
  dsimp only [t84905, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t121884_ok,t121885_ok,t121886_ok,t121887_ok]
  decide +kernel
def t84904 : CertTree := (.branch false t121880 [(2,t121881),(4,t121882),(6,t121883)])
theorem t84904_ok : checkTreeNode 12 85 11 [1,5,0,2,0,8,0,4,9,7,3] [] [] t84904 = true := by
  dsimp only [t84904, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t121880_ok,t121881_ok,t121882_ok,t121883_ok]
  decide +kernel
def t84903 : CertTree := (.branch false t121876 [(2,t121877),(4,t121878),(8,t121879)])
theorem t84903_ok : checkTreeNode 12 85 11 [1,5,0,2,0,8,9,4,0,7,3] [] [] t84903 = true := by
  dsimp only [t84903, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t121876_ok,t121877_ok,t121878_ok,t121879_ok]
  decide +kernel
def t84902 : CertTree := (.advance 3 5 t121875)
theorem t84902_ok : checkTreeNode 12 85 11 [1,5,0,2,9,8,0,4,0,7,3] [] [] t84902 = true := by
  dsimp only [t84902, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t121875_ok]
  decide +kernel
def t84901 : CertTree := (.conflictDup 5 7 8 10)
theorem t84901_ok : checkTreeNode 12 85 11 [1,5,0,2,0,7,10,4,9,8,3] [] [] t84901 = true := by
  decide +kernel
def t84900 : CertTree := (.conflictDup 4 6 8 10)
theorem t84900_ok : checkTreeNode 12 85 11 [1,5,0,2,10,7,0,4,9,8,3] [] [] t84900 = true := by
  decide +kernel
def t84899 : CertTree := (.conflictDup 1 4 8 10)
theorem t84899_ok : checkTreeNode 12 85 11 [1,5,10,2,0,7,0,4,9,8,3] [] [] t84899 = true := by
  decide +kernel
def t84898 : CertTree := (.dual 48 [(2,p 0x1724e622394834518828c2),(1,p 0x1320e61e31482c418820c2),(2,p 0x1120e61e314824418820c2),(3,p 0x111ce61a29481c318818c2),(1,p 0x739c294a)] [])
theorem t84898_ok : checkTreeNode 12 85 11 [1,5,0,2,0,7,0,4,9,8,3] [10] [] t84898 = true := by
  decide +kernel
def t84897 : CertTree := (.dual 10003 [(476,p 0x2239482c418820c2),(953,p 0x1e31482c418820c2)] [])
theorem t84897_ok : checkTreeNode 12 85 11 [1,5,0,2,0,7,9,4,10,8,3] [] [] t84897 = true := by
  decide +kernel
def t84896 : CertTree := (.dual 9998 [(769,p 0xb96940b49c524c3c618830c2),(1539,p 0x4a52)] [])
theorem t84896_ok : checkTreeNode 12 85 11 [1,5,0,2,10,7,9,4,0,8,3] [] [] t84896 = true := by
  decide +kernel
def t84895 : CertTree := (.conflictDup 0 3 5 7)
theorem t84895_ok : checkTreeNode 12 85 11 [1,5,10,2,0,7,9,4,0,8,3] [] [] t84895 = true := by
  decide +kernel
def t84894 : CertTree := (.dual 48 [(2,p 0x5cb4a05a4e252622394834518828c2),(1,p 0x2e5a5025271e31482c418820c2),(2,p 0x172d281e314824418820c2),(3,p 0x2d291a29481c318818c2),(1,p 0x294a)] [])
theorem t84894_ok : checkTreeNode 12 85 11 [1,5,0,2,0,7,9,4,0,8,3] [10] [] t84894 = true := by
  decide +kernel
def t48934 : CertTree := (.branch false t84914 [(2,t84915),(4,t84916),(6,t84917),(8,t84918)])
theorem t48934_ok : checkTreeNode 12 85 10 [1,7,0,2,0,5,0,4,0,6,3] [] [] t48934 = true := by
  dsimp only [t48934, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t84914_ok,t84915_ok,t84916_ok,t84917_ok,t84918_ok]
  decide +kernel
def t48933 : CertTree := (.branch false t84910 [(2,t84911),(4,t84912),(6,t84913)])
theorem t48933_ok : checkTreeNode 12 85 10 [1,6,0,2,0,5,0,4,9,8,3] [] [] t48933 = true := by
  dsimp only [t48933, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t84910_ok,t84911_ok,t84912_ok,t84913_ok]
  decide +kernel
def t48932 : CertTree := (.branch false t84906 [(2,t84907),(4,t84908),(8,t84909)])
theorem t48932_ok : checkTreeNode 12 85 10 [1,6,0,2,0,5,9,4,0,8,3] [] [] t48932 = true := by
  dsimp only [t48932, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t84906_ok,t84907_ok,t84908_ok,t84909_ok]
  decide +kernel
def t48931 : CertTree := (.conflictDup 3 5 9 11)
theorem t48931_ok : checkTreeNode 12 85 10 [1,6,0,2,9,5,0,4,0,8,3] [] [] t48931 = true := by
  decide +kernel
def t48930 : CertTree := (.conflictDup 2 4 9 11)
theorem t48930_ok : checkTreeNode 12 85 10 [1,6,9,2,0,5,0,4,0,8,3] [] [] t48930 = true := by
  decide +kernel
def t48929 : CertTree := (.dual 48 [(2,p 0xb96941724e622394834518828c2),(1,p 0xb96941320e61e31482c418820c2),(2,p 0xb96941120e61e314824418820c2),(3,p 0x1694911ce61a29481c318818c2),(1,p 0x739c294a)] [])
theorem t48929_ok : checkTreeNode 12 85 10 [1,6,0,2,0,5,0,4,0,8,3] [9] [] t48929 = true := by
  decide +kernel
def t48928 : CertTree := (.dual 10002 [(1667,p 0x89a314824418820c2),(1666,p 0x6962948)] [])
theorem t48928_ok : checkTreeNode 12 85 10 [1,5,0,2,0,0,8,4,9,7,3] [] [] t48928 = true := by
  decide +kernel
def t48927 : CertTree := (.advance 9 11 t84905)
theorem t48927_ok : checkTreeNode 12 85 10 [1,5,0,2,0,9,8,4,0,7,3] [] [] t48927 = true := by
  dsimp only [t48927, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t84905_ok]
  decide +kernel
def t48926 : CertTree := (.dual 9 [(1,p 0x5cb4a05a4e44831441882c518828c2)] [])
theorem t48926_ok : checkTreeNode 12 85 10 [1,5,0,2,9,0,8,4,0,7,3] [] [] t48926 = true := by
  decide +kernel
def t48925 : CertTree := (.dual 10000 [(3333,p 0x5494a06962948),(3334,p 0x1a294a)] [])
theorem t48925_ok : checkTreeNode 12 85 10 [1,5,9,2,0,0,8,4,0,7,3] [] [] t48925 = true := by
  decide +kernel
def t48924 : CertTree := (.dual 48 [(2,p 0xb96940b49c9a2394834518828c2),(1,p 0xb96940949c89e31482c418820c2),(2,p 0x5cb4a089e314824418820c2),(3,p 0xb4a479a29481c318818c2),(1,p 0x1a294a)] [])
theorem t48924_ok : checkTreeNode 12 85 10 [1,5,0,2,0,0,8,4,0,7,3] [9] [] t48924 = true := by
  decide +kernel
def t48923 : CertTree := (.advance 9 11 t84904)
theorem t48923_ok : checkTreeNode 12 85 10 [1,5,0,2,0,8,0,4,9,7,3] [] [] t48923 = true := by
  dsimp only [t48923, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t84904_ok]
  decide +kernel
def t48922 : CertTree := (.advance 9 11 t84903)
theorem t48922_ok : checkTreeNode 12 85 10 [1,5,0,2,0,8,9,4,0,7,3] [] [] t48922 = true := by
  dsimp only [t48922, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t84903_ok]
  decide +kernel
def t48921 : CertTree := (.advance 9 11 t84902)
theorem t48921_ok : checkTreeNode 12 85 10 [1,5,0,2,9,8,0,4,0,7,3] [] [] t48921 = true := by
  dsimp only [t48921, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t84902_ok]
  decide +kernel
def t48920 : CertTree := (.dual 8 [(1,p 0xb92941120e61a3148),(1,p 0xb9294111ce61a2948),(1,p 0x739c294a)] [])
theorem t48920_ok : checkTreeNode 12 85 10 [1,5,9,2,0,8,0,4,0,7,3] [] [] t48920 = true := by
  decide +kernel
def t48919 : CertTree := (.dual 48 [(2,p 0xb96941724e622394834518828c2),(1,p 0xb96941320e61e31482c418820c2),(2,p 0xb96941120e61e314824418820c2),(3,p 0x1694911ce61a29481c318818c2),(1,p 0x739c294a)] [])
theorem t48919_ok : checkTreeNode 12 85 10 [1,5,0,2,0,8,0,4,0,7,3] [9] [] t48919 = true := by
  decide +kernel
def t48918 : CertTree := (.branch false t84898 [(2,t84899),(4,t84900),(6,t84901)])
theorem t48918_ok : checkTreeNode 12 85 10 [1,5,0,2,0,7,0,4,9,8,3] [] [] t48918 = true := by
  dsimp only [t48918, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t84898_ok,t84899_ok,t84900_ok,t84901_ok]
  decide +kernel
def t48917 : CertTree := (.branch false t84894 [(2,t84895),(4,t84896),(8,t84897)])
theorem t48917_ok : checkTreeNode 12 85 10 [1,5,0,2,0,7,9,4,0,8,3] [] [] t48917 = true := by
  dsimp only [t48917, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t84894_ok,t84895_ok,t84896_ok,t84897_ok]
  decide +kernel
def t48916 : CertTree := (.conflictDup 3 5 9 11)
theorem t48916_ok : checkTreeNode 12 85 10 [1,5,0,2,9,7,0,4,0,8,3] [] [] t48916 = true := by
  decide +kernel
def t48915 : CertTree := (.conflictDup 2 4 9 11)
theorem t48915_ok : checkTreeNode 12 85 10 [1,5,9,2,0,7,0,4,0,8,3] [] [] t48915 = true := by
  decide +kernel
def t48914 : CertTree := (.dual 48 [(2,p 0xb96941724e622394834518828c2),(1,p 0xb96941320e61e31482c418820c2),(2,p 0xb96941120e61e314824418820c2),(3,p 0x1694911ce61a29481c318818c2),(1,p 0x739c294a)] [])
theorem t48914_ok : checkTreeNode 12 85 10 [1,5,0,2,0,7,0,4,0,8,3] [9] [] t48914 = true := by
  decide +kernel
def t48913 : CertTree := (.conflictDup 7 9 9 11)
theorem t48913_ok : checkTreeNode 12 85 10 [1,5,0,2,0,7,0,4,8,9,3] [] [] t48913 = true := by
  decide +kernel
def t48912 : CertTree := (.dual 6 [(1,p 0x2e5a922d481e394824418820c2)] [])
theorem t48912_ok : checkTreeNode 12 85 10 [1,5,0,2,0,7,9,4,8,0,3] [] [] t48912 = true := by
  decide +kernel
def t48911 : CertTree := (.dual 9998 [(833,p 0xb96a48b520b92730839441c834618830c2),(3334,p 0x5294)] [])
theorem t48911_ok : checkTreeNode 12 85 10 [1,5,0,2,9,7,0,4,8,0,3] [] [] t48911 = true := by
  decide +kernel
def t48910 : CertTree := (.dual 48 [(2,p 0xb96a48b520b9273111ca40c51852882942),(1,p 0x2e5a922d482641cc3c62902946),(2,p 0x172d4916a41120e61e3148),(3,p 0xb96a4911ce61a2948),(1,p 0x16a50739c294a)] [])
theorem t48910_ok : checkTreeNode 12 85 10 [1,5,9,2,0,7,0,4,8,0,3] [] [] t48910 = true := by
  decide +kernel
def t48909 : CertTree := (.dual 48 [(2,p 0x172d4916a41724e622394834518828c2),(1,p 0x172d4916a41320e61e31482c418820c2),(2,p 0x172d4916a41120e61e314824418820c2),(3,p 0xb96a4911ce61a29481c318818c2),(1,p 0x16a50739c294a)] [])
theorem t48909_ok : checkTreeNode 12 85 10 [1,5,0,2,0,7,0,4,8,0,3] [9] [] t48909 = true := by
  decide +kernel
def t48908 : CertTree := (.conflictDup 6 8 9 11)
theorem t48908_ok : checkTreeNode 12 85 10 [1,5,0,2,0,7,8,4,0,9,3] [] [] t48908 = true := by
  decide +kernel
def t48907 : CertTree := (.dual 6 [(1,p 0x2e5a922d481e394824418820c2)] [])
theorem t48907_ok : checkTreeNode 12 85 10 [1,5,0,2,0,7,8,4,9,0,3] [] [] t48907 = true := by
  decide +kernel
def t48906 : CertTree := (.dual 10000 [(833,p 0x175cb4a0524e2c518828c2),(417,p 0x175cb4a0524e24418820c2),(1250,p 0x5294)] [])
theorem t48906_ok : checkTreeNode 12 85 10 [1,5,0,2,9,7,8,4,0,0,3] [] [] t48906 = true := by
  decide +kernel
def t48905 : CertTree := (.conflictDup 0 3 5 7)
theorem t48905_ok : checkTreeNode 12 85 10 [1,5,9,2,0,7,8,4,0,0,3] [] [] t48905 = true := by
  decide +kernel
def t48904 : CertTree := (.dual 48 [(2,p 0x175cb4a05a4e252622394834518828c2),(1,p 0xbae5a5025271e31482c418820c2),(2,p 0x5d72d281e314824418820c2),(3,p 0x172d291a29481c318818c2),(1,p 0xb528294a)] [])
theorem t48904_ok : checkTreeNode 12 85 10 [1,5,0,2,0,7,8,4,0,0,3] [9] [] t48904 = true := by
  decide +kernel
def t25163 : CertTree := (.advance 9 11 t48934)
theorem t25163_ok : checkTreeNode 12 85 9 [1,7,0,2,0,5,0,4,0,6,3] [] [] t25163 = true := by
  dsimp only [t25163, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t48934_ok]
  decide +kernel
def t25162 : CertTree := (.branch false t48929 [(2,t48930),(4,t48931),(6,t48932),(8,t48933)])
theorem t25162_ok : checkTreeNode 12 85 9 [1,6,0,2,0,5,0,4,0,8,3] [] [] t25162 = true := by
  dsimp only [t25162, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t48929_ok,t48930_ok,t48931_ok,t48932_ok,t48933_ok]
  decide +kernel
def t25161 : CertTree := (.dual 10005 [(385,p 0x172d4916a4172ce626494834618830c2),(769,p 0x172d4916a41320e61a31482c418820c2)] [])
theorem t25161_ok : checkTreeNode 12 85 9 [1,6,0,2,0,5,0,4,8,0,3] [] [] t25161 = true := by
  decide +kernel
def t25160 : CertTree := (.dual 16 [(1,p 0x175cb4a05a4e252622414834518828c2),(1,p 0xbae525025271a314824418820c2)] [])
theorem t25160_ok : checkTreeNode 12 85 9 [1,6,0,2,0,5,8,4,0,0,3] [] [] t25160 = true := by
  decide +kernel
def t25159 : CertTree := (.dual 9998 [(417,p 0x175cb4a0b92730939441c834618830c2),(416,p 0x175cb4a0a92730839441c834618830c2),(1667,p 0x2a4a52)] [])
theorem t25159_ok : checkTreeNode 12 85 9 [1,6,0,2,8,5,0,4,0,0,3] [] [] t25159 = true := by
  decide +kernel
def t25158 : CertTree := (.dual 16 [(2,p 0x5d72d282641cc3c62902946),(1,p 0x2e992941120e61a2948),(1,p 0xa528294a)] [])
theorem t25158_ok : checkTreeNode 12 85 9 [1,6,8,2,0,5,0,4,0,0,3] [] [] t25158 = true := by
  decide +kernel
def t25157 : CertTree := (.dual 48 [(2,p 0x2eb96941724e622394834518828c2),(1,p 0x2eb96941320e61e31482c418820c2),(2,p 0x2eb96941120e61e314824418820c2),(3,p 0xb9694911ce61a29481c318818c2),(1,p 0x16a50739c294a)] [])
theorem t25157_ok : checkTreeNode 12 85 9 [1,6,0,2,0,5,0,4,0,0,3] [8] [] t25157 = true := by
  decide +kernel
def t25156 : CertTree := (.dual 10002 [(1667,p 0x2689a314824418820c2),(1666,p 0x1e6962948)] [])
theorem t25156_ok : checkTreeNode 12 85 9 [1,5,0,2,0,0,0,4,8,7,3] [] [] t25156 = true := by
  decide +kernel
def t25155 : CertTree := (.branch false t48924 [(2,t48925),(4,t48926),(5,t48927),(8,t48928)])
theorem t25155_ok : checkTreeNode 12 85 9 [1,5,0,2,0,0,8,4,0,7,3] [] [] t25155 = true := by
  dsimp only [t25155, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t48924_ok,t48925_ok,t48926_ok,t48927_ok,t48928_ok]
  decide +kernel
def t25154 : CertTree := (.branch false t48919 [(2,t48920),(4,t48921),(6,t48922),(8,t48923)])
theorem t25154_ok : checkTreeNode 12 85 9 [1,5,0,2,0,8,0,4,0,7,3] [] [] t25154 = true := by
  dsimp only [t25154, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t48919_ok,t48920_ok,t48921_ok,t48922_ok,t48923_ok]
  decide +kernel
def t25153 : CertTree := (.conflictDup 3 5 9 11)
theorem t25153_ok : checkTreeNode 12 85 9 [1,5,0,2,8,0,0,4,0,7,3] [] [] t25153 = true := by
  decide +kernel
def t25152 : CertTree := (.conflictDup 2 4 9 11)
theorem t25152_ok : checkTreeNode 12 85 9 [1,5,8,2,0,0,0,4,0,7,3] [] [] t25152 = true := by
  decide +kernel
def t25151 : CertTree := (.dual 48 [(2,p 0x172d282e9a2394834518828c2),(1,p 0x172d282689e31482c418820c2),(2,p 0x172d282289e314824418820c2),(3,p 0x2d292279a29481c318818c2),(1,p 0x79a294a)] [])
theorem t25151_ok : checkTreeNode 12 85 9 [1,5,0,2,0,0,0,4,0,7,3] [8] [] t25151 = true := by
  decide +kernel
def t25150 : CertTree := (.conflictDup 6 8 9 11)
theorem t25150_ok : checkTreeNode 12 85 9 [1,5,0,2,0,0,7,4,0,8,3] [] [] t25150 = true := by
  decide +kernel
def t25149 : CertTree := (.dual 10000 [(256,p 0x172d4916a40b51c9a239482c518828c2),(513,p 0x172d4916a40b51c99e39482c518828c2),(257,p 0x172d4916a40b51c99e394824418820c2),(256,p 0xb96a48b52089e314824418820c2)] [])
theorem t25149_ok : checkTreeNode 12 85 9 [1,5,0,2,0,0,7,4,8,0,3] [] [] t25149 = true := by
  decide +kernel
def t25148 : CertTree := (.dual 16 [(1,p 0x175cb4a05a4e252622414834518828c2),(1,p 0xbae525025271a314824418820c2)] [])
theorem t25148_ok : checkTreeNode 12 85 9 [1,5,0,2,0,8,7,4,0,0,3] [] [] t25148 = true := by
  decide +kernel
def t25147 : CertTree := (.dual 10 [(1,p 0x175cb4a05a4e4c8314398834518828c2)] [])
theorem t25147_ok : checkTreeNode 12 85 9 [1,5,0,2,8,0,7,4,0,0,3] [] [] t25147 = true := by
  decide +kernel
def t25146 : CertTree := (.dual 10000 [(64,p 0x175cb4a04a4e44f18a40c51852882942),(1019,p 0x5d72d281293913c62902946),(63,p 0x5d725281293913c62902946),(128,p 0x175c94a089e2948),(382,p 0x5cb4a479a2948),(382,p 0x1725291a314a),(64,p 0x1525291a314a),(382,p 0x294a1a294a)] [])
theorem t25146_ok : checkTreeNode 12 85 9 [1,5,8,2,0,0,7,4,0,0,3] [] [] t25146 = true := by
  decide +kernel
def t25145 : CertTree := (.dual 48 [(2,p 0x2eb96940b49c9a2394834518828c2),(1,p 0x2eb96940949c89e31482c418820c2),(2,p 0x175cb4a089e314824418820c2),(3,p 0x5cb4a479a29481c318818c2),(1,p 0x2d4a1a294a)] [])
theorem t25145_ok : checkTreeNode 12 85 9 [1,5,0,2,0,0,7,4,0,0,3] [8] [] t25145 = true := by
  decide +kernel
def t25144 : CertTree := (.branch false t48914 [(2,t48915),(4,t48916),(6,t48917),(8,t48918)])
theorem t25144_ok : checkTreeNode 12 85 9 [1,5,0,2,0,7,0,4,0,8,3] [] [] t25144 = true := by
  dsimp only [t25144, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t48914_ok,t48915_ok,t48916_ok,t48917_ok,t48918_ok]
  decide +kernel
def t25143 : CertTree := (.branch false t48909 [(2,t48910),(4,t48911),(6,t48912),(9,t48913)])
theorem t25143_ok : checkTreeNode 12 85 9 [1,5,0,2,0,7,0,4,8,0,3] [] [] t25143 = true := by
  dsimp only [t25143, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t48909_ok,t48910_ok,t48911_ok,t48912_ok,t48913_ok]
  decide +kernel
def t25142 : CertTree := (.branch false t48904 [(2,t48905),(4,t48906),(8,t48907),(9,t48908)])
theorem t25142_ok : checkTreeNode 12 85 9 [1,5,0,2,0,7,8,4,0,0,3] [] [] t25142 = true := by
  dsimp only [t25142, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t48904_ok,t48905_ok,t48906_ok,t48907_ok,t48908_ok]
  decide +kernel
def t25141 : CertTree := (.dual 9998 [(417,p 0x175cb4a0b92730939441c834618830c2),(416,p 0x175cb4a0a92730839441c834618830c2),(1667,p 0x2a4a52)] [])
theorem t25141_ok : checkTreeNode 12 85 9 [1,5,0,2,8,7,0,4,0,0,3] [] [] t25141 = true := by
  decide +kernel
def t25140 : CertTree := (.dual 16 [(2,p 0x5d72d282641cc3c62902946),(1,p 0x2e992941120e61a2948),(1,p 0xa528294a)] [])
theorem t25140_ok : checkTreeNode 12 85 9 [1,5,8,2,0,7,0,4,0,0,3] [] [] t25140 = true := by
  decide +kernel
def t25139 : CertTree := (.dual 48 [(2,p 0x2eb96941724e622394834518828c2),(1,p 0x2eb96941320e61e31482c418820c2),(2,p 0x2eb96941120e61e314824418820c2),(3,p 0xb9694911ce61a29481c318818c2),(1,p 0x16a50739c294a)] [])
theorem t25139_ok : checkTreeNode 12 85 9 [1,5,0,2,0,7,0,4,0,0,3] [8] [] t25139 = true := by
  decide +kernel
def t12273 : CertTree := (.dual 10000 [(256,p 0x2a49cc3c72905922082),(1026,p 0x2641cc3c62905922082),(513,p 0x2239cc34629048a1082),(641,p 0xa1082)] [])
theorem t12273_ok : checkTreeNode 12 85 8 [1,0,0,2,0,5,0,4,7,6,3] [] [] t12273 = true := by
  decide +kernel
def t12272 : CertTree := (.dual 9998 [(833,p 0xb96940b49c5a4c4482906962882),(1667,p 0x38a1082)] [])
theorem t12272_ok : checkTreeNode 12 85 8 [1,0,0,2,0,5,7,4,0,6,3] [] [] t12272 = true := by
  decide +kernel
def t12271 : CertTree := (.conflictDup 3 5 9 11)
theorem t12271_ok : checkTreeNode 12 85 8 [1,0,0,2,7,5,0,4,0,6,3] [] [] t12271 = true := by
  decide +kernel
def t12270 : CertTree := (.conflictDup 2 4 9 11)
theorem t12270_ok : checkTreeNode 12 85 8 [1,0,7,2,0,5,0,4,0,6,3] [] [] t12270 = true := by
  decide +kernel
def t12269 : CertTree := (.advance 0 2 t25163)
theorem t12269_ok : checkTreeNode 12 85 8 [1,7,0,2,0,5,0,4,0,6,3] [] [] t12269 = true := by
  dsimp only [t12269, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t25163_ok]
  decide +kernel
def t12268 : CertTree := (.dual 48 [(2,p 0x172d282e49cc4472906962882),(1,p 0x172d282641cc3c62905922082),(2,p 0x172d282241cc3c62904922082),(3,p 0x2d292239cc34529038e1882),(1,p 0x39ce14a50a1082)] [])
theorem t12268_ok : checkTreeNode 12 85 8 [1,0,0,2,0,5,0,4,0,6,3] [7] [] t12268 = true := by
  decide +kernel
def t12267 : CertTree := (.branch false t25157 [(2,t25158),(4,t25159),(6,t25160),(8,t25161),(9,t25162)])
theorem t12267_ok : checkTreeNode 12 85 8 [1,6,0,2,0,5,0,4,0,0,3] [] [] t12267 = true := by
  dsimp only [t12267, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t25157_ok,t25158_ok,t25159_ok,t25160_ok,t25161_ok,t25162_ok]
  decide +kernel
def t12266 : CertTree := (.branch false t25151 [(2,t25152),(4,t25153),(5,t25154),(6,t25155),(8,t25156)])
theorem t12266_ok : checkTreeNode 12 85 8 [1,5,0,2,0,0,0,4,0,7,3] [] [] t12266 = true := by
  dsimp only [t12266, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t25151_ok,t25152_ok,t25153_ok,t25154_ok,t25155_ok,t25156_ok]
  decide +kernel
def t12265 : CertTree := (.dual 10005 [(455,p 0x2e5a922d482e9a2414834518828c2),(909,p 0x2e5a922d482689a314824418820c2),(454,p 0xb5286962948)] [])
theorem t12265_ok : checkTreeNode 12 85 8 [1,5,0,2,0,0,0,4,7,0,3] [] [] t12265 = true := by
  decide +kernel
def t12264 : CertTree := (.branch false t25145 [(2,t25146),(4,t25147),(5,t25148),(8,t25149),(9,t25150)])
theorem t12264_ok : checkTreeNode 12 85 8 [1,5,0,2,0,0,7,4,0,0,3] [] [] t12264 = true := by
  dsimp only [t12264, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t25145_ok,t25146_ok,t25147_ok,t25148_ok,t25149_ok,t25150_ok]
  decide +kernel
def t12263 : CertTree := (.branch false t25139 [(2,t25140),(4,t25141),(6,t25142),(8,t25143),(9,t25144)])
theorem t12263_ok : checkTreeNode 12 85 8 [1,5,0,2,0,7,0,4,0,0,3] [] [] t12263 = true := by
  dsimp only [t12263, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t25139_ok,t25140_ok,t25141_ok,t25142_ok,t25143_ok,t25144_ok]
  decide +kernel
def t12262 : CertTree := (.dual 10000 [(615,p 0x2eb9694174c8314418834518828c2),(308,p 0x2eb96941344731431882c518828c2),(154,p 0x2eb96941344631431882c418820c2),(615,p 0x5c94a4318c)] [])
theorem t12262_ok : checkTreeNode 12 85 8 [1,5,0,2,7,0,0,4,0,0,3] [] [] t12262 = true := by
  decide +kernel
def t12261 : CertTree := (.dual 10000 [(64,p 0x2eb96941344f18a40c51852882942),(1019,p 0xbae5a504d13c62902946),(63,p 0xbae4a504d13c62902946),(128,p 0x5d725282289e2948),(382,p 0x172d292279a2948),(382,p 0x5c94a479a314a),(64,p 0x5494a479a314a),(382,p 0xa52879a294a)] [])
theorem t12261_ok : checkTreeNode 12 85 8 [1,5,7,2,0,0,0,4,0,0,3] [] [] t12261 = true := by
  decide +kernel
def t12260 : CertTree := (.dual 48 [(2,p 0x5d72d282e9a2394834518828c2),(1,p 0x5d72d282689e31482c418820c2),(2,p 0x5d72d282289e314824418820c2),(3,p 0x172d292279a29481c318818c2),(1,p 0xb52879a294a)] [])
theorem t12260_ok : checkTreeNode 12 85 8 [1,5,0,2,0,0,0,4,0,0,3] [7] [] t12260 = true := by
  decide +kernel
def t5167 : CertTree := (.branch false t12268 [(1,t12269),(2,t12270),(4,t12271),(6,t12272),(8,t12273)])
theorem t5167_ok : checkTreeNode 12 85 7 [1,0,0,2,0,5,0,4,0,6,3] [] [] t5167 = true := by
  dsimp only [t5167, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t12268_ok,t12269_ok,t12270_ok,t12271_ok,t12272_ok,t12273_ok]
  decide +kernel
def t5166 : CertTree := (.dual 9998 [(270,p 0x2e5a922d482e59cc4c929069a3082),(271,p 0x2e5a922d482641cc3c62905922082),(810,p 0x2e5a922d482641cc3462904922082),(203,p 0xb96a48d18a40a1082)] [])
theorem t5166_ok : checkTreeNode 12 85 7 [1,0,0,2,0,5,0,4,6,0,3] [] [] t5166 = true := by
  decide +kernel
def t5165 : CertTree := (.dual 13 [(1,p 0x2eb96940b49c5a4c4482907962882),(1,p 0x5c94a448a1082)] [])
theorem t5165_ok : checkTreeNode 12 85 7 [1,0,0,2,0,5,6,4,0,0,3] [] [] t5165 = true := by
  decide +kernel
def t5164 : CertTree := (.dual 10002 [(531,p 0x2eb96941724e61072873906962882),(439,p 0x2eb96941320e60e72873906962882),(151,p 0x2eb94940739c48a1082),(19,p 0xbae4a501ce70a1082),(15,p 0xbaa4a501ce70a1082),(370,p 0x2e52521ce70a1082),(532,p 0x5a941ce70a1082),(34,p 0x2d4a0a1082)] [])
theorem t5164_ok : checkTreeNode 12 85 7 [1,0,0,2,6,5,0,4,0,0,3] [] [] t5164 = true := by
  decide +kernel
def t5163 : CertTree := (.dual 10000 [(84,p 0x2eb9694172ce622414820a31e3882),(64,p 0x2eb96941320e62239481ca31a3082),(1139,p 0x2eb96941320e61e314814a3122082),(63,p 0x2eb96941120e61e314814a3122082),(190,p 0x1725292241cc18a5122082)] [])
theorem t5163_ok : checkTreeNode 12 85 7 [1,0,6,2,0,5,0,4,0,0,3] [] [] t5163 = true := by
  decide +kernel
def t5162 : CertTree := (.advance 0 2 t12267)
theorem t5162_ok : checkTreeNode 12 85 7 [1,6,0,2,0,5,0,4,0,0,3] [] [] t5162 = true := by
  dsimp only [t5162, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t12267_ok]
  decide +kernel
def t5161 : CertTree := (.dual 48 [(2,p 0x5d72d282e49cc4472906962882),(1,p 0x5d72d282641cc3c62905922082),(2,p 0x5d72d282241cc3c62904922082),(3,p 0x172d292239cc34529038e1882),(1,p 0xb52839ce14a50a1082)] [])
theorem t5161_ok : checkTreeNode 12 85 7 [1,0,0,2,0,5,0,4,0,0,3] [6] [] t5161 = true := by
  decide +kernel
def t5160 : CertTree := (.branch false t12260 [(2,t12261),(4,t12262),(5,t12263),(6,t12264),(8,t12265),(9,t12266)])
theorem t5160_ok : checkTreeNode 12 85 7 [1,5,0,2,0,0,0,4,0,0,3] [] [] t5160 = true := by
  dsimp only [t5160, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t12260_ok,t12261_ok,t12262_ok,t12263_ok,t12264_ok,t12265_ok,t12266_ok]
  decide +kernel
def t1831 : CertTree := (.dual 10003 [(476,p 0x5cb5245a905533c72905922082),(953,p 0x5cb5245a904d13c62905922082),(476,p 0x5a9434b14a40a1082)] [])
theorem t1831_ok : checkTreeNode 12 85 6 [1,0,0,2,0,0,0,4,5,0,3] [] [] t1831 = true := by
  decide +kernel
def t1830 : CertTree := (.dual 10002 [(800,p 0x5d72d281693934482905962882),(133,p 0x5d72d281693933c72905922082),(134,p 0x5d725281293912c52904922082),(533,p 0x16a50631848a1082),(467,p 0x2d4a0a1082)] [])
theorem t1830_ok : checkTreeNode 12 85 6 [1,0,0,2,0,0,5,4,0,0,3] [] [] t1830 = true := by
  decide +kernel
def t1829 : CertTree := (.branch false t5161 [(1,t5162),(2,t5163),(4,t5164),(6,t5165),(8,t5166),(9,t5167)])
theorem t1829_ok : checkTreeNode 12 85 6 [1,0,0,2,0,5,0,4,0,0,3] [] [] t1829 = true := by
  dsimp only [t1829, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t5161_ok,t5162_ok,t5163_ok,t5164_ok,t5165_ok,t5166_ok,t5167_ok]
  decide +kernel
def t1828 : CertTree := (.dual 10002 [(741,p 0x5d72d282e99062883106962882),(370,p 0x5d72d282278c62863105922082),(370,p 0x2e4a5218c60a1082)] [])
theorem t1828_ok : checkTreeNode 12 85 6 [1,0,0,2,5,0,0,4,0,0,3] [] [] t1828 = true := by
  decide +kernel
def t1827 : CertTree := (.dual 10001 [(263,p 0x5d72d282e9a2394818a3162882),(1053,p 0x5d72d282689e314814a3122082),(789,p 0x5a943cd14a50a1082)] [])
theorem t1827_ok : checkTreeNode 12 85 6 [1,0,5,2,0,0,0,4,0,0,3] [] [] t1827 = true := by
  decide +kernel
def t1826 : CertTree := (.advance 0 2 t5160)
theorem t1826_ok : checkTreeNode 12 85 6 [1,5,0,2,0,0,0,4,0,0,3] [] [] t1826 = true := by
  dsimp only [t1826, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t5160_ok]
  decide +kernel
end Pure12L85
