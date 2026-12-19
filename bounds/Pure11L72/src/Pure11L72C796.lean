import Pure11L72C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000

namespace Pure11L72
open LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge
open LeapsInBounds.Golomb
def t229388 : CertTree := (.conflictDup 2 4 6 10)
theorem t229388_ok : checkTreeNode 11 72 17 [2,1,16,10,4,9,8,7,5,6] [] [] t229388 = true := by
  decide +kernel
def t229387 : CertTree := (.dual 30 [(1,p 0x34518828c2),(2,p 0x2c418820c2),(2,p 0x1c318818c2)] [])
theorem t229387_ok : checkTreeNode 11 72 17 [2,1,0,10,4,9,8,7,5,6] [16] [] t229387 = true := by
  decide +kernel
def t227475 : CertTree := (.branch false t229387 [(2,t229388)])
theorem t227475_ok : checkTreeNode 11 72 16 [2,1,0,10,4,9,8,7,5,6] [] [] t227475 = true := by
  dsimp only [t227475, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t229387_ok,t229388_ok]
  decide +kernel
def t227474 : CertTree := (.conflictDup 1 4 6 9)
theorem t227474_ok : checkTreeNode 11 72 16 [2,1,8,15,4,10,6,13,5,7] [] [] t227474 = true := by
  decide +kernel
def t227473 : CertTree := (.dual 30 [(1,p 0x78c41852082902),(2,p 0x68a41842082102),(2,p 0x2908),(1,p 0x2108)] [])
theorem t227473_ok : checkTreeNode 11 72 16 [2,1,8,0,4,10,6,13,5,7] [15] [] t227473 = true := by
  decide +kernel
def t227472 : CertTree := (.conflictDup 3 6 7 10)
theorem t227472_ok : checkTreeNode 11 72 16 [2,1,8,13,4,10,6,15,5,7] [] [] t227472 = true := by
  decide +kernel
def t227471 : CertTree := (.dual 30 [(1,p 0xa94838a418420a),(2,p 0x54a41c420c),(2,p 0x5210)] [])
theorem t227471_ok : checkTreeNode 11 72 16 [2,1,8,13,4,10,6,0,5,7] [15] [] t227471 = true := by
  decide +kernel
def t223891 : CertTree := (.advance 6 8 t227475)
theorem t223891_ok : checkTreeNode 11 72 15 [2,1,0,10,4,9,8,7,5,6] [] [] t223891 = true := by
  dsimp only [t223891, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t227475_ok]
  decide +kernel
def t223890 : CertTree := (.conflictDup 2 4 7 10)
theorem t223890_ok : checkTreeNode 11 72 15 [2,1,8,14,4,13,6,10,5,7] [] [] t223890 = true := by
  decide +kernel
def t223889 : CertTree := (.dual 30 [(1,p 0x78c41852082902),(2,p 0x68a41842082102),(2,p 0x2908),(1,p 0x2108)] [])
theorem t223889_ok : checkTreeNode 11 72 15 [2,1,8,0,4,13,6,10,5,7] [14] [] t223889 = true := by
  decide +kernel
def t223888 : CertTree := (.branch false t227473 [(3,t227474)])
theorem t223888_ok : checkTreeNode 11 72 15 [2,1,8,0,4,10,6,13,5,7] [] [] t223888 = true := by
  dsimp only [t223888, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t227473_ok,t227474_ok]
  decide +kernel
def t223887 : CertTree := (.branch false t227471 [(7,t227472)])
theorem t223887_ok : checkTreeNode 11 72 15 [2,1,8,13,4,10,6,0,5,7] [] [] t223887 = true := by
  dsimp only [t223887, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t227471_ok,t227472_ok]
  decide +kernel
def t215370 : CertTree := (.conflictDup 1 3 8 10)
theorem t215370_ok : checkTreeNode 11 72 14 [2,1,13,6,4,7,8,12,9,5] [] [] t215370 = true := by
  decide +kernel
def t215369 : CertTree := (.dual 30 [(1,p 0x34518828c2),(2,p 0x2c418820c2),(2,p 0x1c318818c2)] [])
theorem t215369_ok : checkTreeNode 11 72 14 [2,1,0,6,4,7,8,12,9,5] [13] [] t215369 = true := by
  decide +kernel
def t215368 : CertTree := (.advance 3 5 t223891)
theorem t215368_ok : checkTreeNode 11 72 14 [2,1,0,10,4,9,8,7,5,6] [] [] t215368 = true := by
  dsimp only [t215368, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t223891_ok]
  decide +kernel
def t215367 : CertTree := (.branch false t223889 [(3,t223890)])
theorem t215367_ok : checkTreeNode 11 72 14 [2,1,8,0,4,13,6,10,5,7] [] [] t215367 = true := by
  dsimp only [t215367, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t223889_ok,t223890_ok]
  decide +kernel
def t215366 : CertTree := (.conflictDup 1 4 7 10)
theorem t215366_ok : checkTreeNode 11 72 14 [2,1,8,13,4,0,6,10,5,7] [] [] t215366 = true := by
  decide +kernel
def t215365 : CertTree := (.dual 30 [(1,p 0x54831478c41852082902),(2,p 0x44731468a41842082102),(2,p 0x3c63142908),(1,p 0x63182108)] [])
theorem t215365_ok : checkTreeNode 11 72 14 [2,1,8,0,4,0,6,10,5,7] [13] [] t215365 = true := by
  decide +kernel
def t215364 : CertTree := (.advance 4 6 t223888)
theorem t215364_ok : checkTreeNode 11 72 14 [2,1,8,0,4,10,6,13,5,7] [] [] t215364 = true := by
  dsimp only [t215364, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t223888_ok]
  decide +kernel
def t215363 : CertTree := (.advance 4 6 t223887)
theorem t215363_ok : checkTreeNode 11 72 14 [2,1,8,13,4,10,6,0,5,7] [] [] t215363 = true := by
  dsimp only [t215363, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t223887_ok]
  decide +kernel
def t215362 : CertTree := (.dual 30 [(1,p 0x15290714830841478c41852082902),(2,p 0xa94838841868a41842082102),(2,p 0xa4202908),(1,p 0x2108)] [])
theorem t215362_ok : checkTreeNode 11 72 14 [2,1,8,0,4,10,6,0,5,7] [13] [] t215362 = true := by
  decide +kernel
def t197906 : CertTree := (.conflictDup 1 5 7 10)
theorem t197906_ok : checkTreeNode 11 72 13 [2,1,12,6,4,9,8,7,11,5] [] [] t197906 = true := by
  decide +kernel
def t197905 : CertTree := (.dual 30 [(1,p 0x34518828c2),(2,p 0x2c418820c2),(2,p 0x1c318818c2)] [])
theorem t197905_ok : checkTreeNode 11 72 13 [2,1,0,6,4,9,8,7,11,5] [12] [] t197905 = true := by
  decide +kernel
def t197904 : CertTree := (.conflictDup 4 7 7 9)
theorem t197904_ok : checkTreeNode 11 72 13 [2,1,0,6,4,7,9,12,8,5] [] [] t197904 = true := by
  decide +kernel
def t197903 : CertTree := (.conflictDup 1 3 8 10)
theorem t197903_ok : checkTreeNode 11 72 13 [2,1,12,6,4,7,9,0,8,5] [] [] t197903 = true := by
  decide +kernel
def t197902 : CertTree := (.dual 30 [(1,p 0xa94838a418420a34518828c2),(2,p 0x54a41c420c2c418820c2),(2,p 0x52101c318818c2)] [])
theorem t197902_ok : checkTreeNode 11 72 13 [2,1,0,6,4,7,9,0,8,5] [12] [] t197902 = true := by
  decide +kernel
def t197901 : CertTree := (.branch false t215369 [(2,t215370)])
theorem t197901_ok : checkTreeNode 11 72 13 [2,1,0,6,4,7,8,12,9,5] [] [] t197901 = true := by
  dsimp only [t197901, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t215369_ok,t215370_ok]
  decide +kernel
def t197900 : CertTree := (.conflictDup 0 3 5 7)
theorem t197900_ok : checkTreeNode 11 72 13 [2,1,12,6,4,7,8,0,9,5] [] [] t197900 = true := by
  decide +kernel
def t197899 : CertTree := (.dual 30 [(1,p 0xa94838a418420a34518828c2),(2,p 0x54a41c420c2c418820c2),(2,p 0x52101c318818c2)] [])
theorem t197899_ok : checkTreeNode 11 72 13 [2,1,0,6,4,7,8,0,9,5] [12] [] t197899 = true := by
  decide +kernel
def t197898 : CertTree := (.advance 4 6 t215368)
theorem t197898_ok : checkTreeNode 11 72 13 [2,1,0,10,4,9,8,7,5,6] [] [] t197898 = true := by
  dsimp only [t197898, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t215368_ok]
  decide +kernel
def t197897 : CertTree := (.branch false t215365 [(3,t215366),(5,t215367)])
theorem t197897_ok : checkTreeNode 11 72 13 [2,1,8,0,4,0,6,10,5,7] [] [] t197897 = true := by
  dsimp only [t197897, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t215365_ok,t215366_ok,t215367_ok]
  decide +kernel
def t197896 : CertTree := (.branch false t215362 [(3,t215363),(7,t215364)])
theorem t197896_ok : checkTreeNode 11 72 13 [2,1,8,0,4,10,6,0,5,7] [] [] t197896 = true := by
  dsimp only [t197896, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t215362_ok,t215363_ok,t215364_ok]
  decide +kernel
def t197895 : CertTree := (.conflictDup 4 6 7 9)
theorem t197895_ok : checkTreeNode 11 72 13 [2,1,7,0,4,12,6,11,5,9] [] [] t197895 = true := by
  decide +kernel
def t197894 : CertTree := (.conflictDup 3 5 7 9)
theorem t197894_ok : checkTreeNode 11 72 13 [2,1,7,12,4,0,6,11,5,9] [] [] t197894 = true := by
  decide +kernel
def t197893 : CertTree := (.dual 30 [(1,p 0x54831478c41852082902),(2,p 0x44731468a41842082102),(2,p 0x3c63142908),(1,p 0x63182108)] [])
theorem t197893_ok : checkTreeNode 11 72 13 [2,1,7,0,4,0,6,11,5,9] [12] [] t197893 = true := by
  decide +kernel
def t197892 : CertTree := (.conflictDup 5 7 7 9)
theorem t197892_ok : checkTreeNode 11 72 13 [2,1,7,0,4,11,6,12,5,9] [] [] t197892 = true := by
  decide +kernel
def t197891 : CertTree := (.dual 5 [(1,p 0x2a4a0e)] [])
theorem t197891_ok : checkTreeNode 11 72 13 [2,1,7,12,4,11,6,0,5,9] [] [] t197891 = true := by
  decide +kernel
def t197890 : CertTree := (.dual 30 [(1,p 0x15290714830841478c41852082902),(2,p 0xa94838841868a41842082102),(2,p 0xa4202908),(1,p 0x2108)] [])
theorem t197890_ok : checkTreeNode 11 72 13 [2,1,7,0,4,11,6,0,5,9] [12] [] t197890 = true := by
  decide +kernel
def t169933 : CertTree := (.conflictDup 5 7 7 10)
theorem t169933_ok : checkTreeNode 11 72 12 [2,1,0,6,4,11,9,8,7,5] [] [] t169933 = true := by
  decide +kernel
def t169932 : CertTree := (.conflictDup 1 3 8 10)
theorem t169932_ok : checkTreeNode 11 72 12 [2,1,11,6,4,0,9,8,7,5] [] [] t169932 = true := by
  decide +kernel
def t169931 : CertTree := (.dual 30 [(1,p 0x548314398834518828c2),(2,p 0x44731431882c418820c2),(2,p 0x1e318a1c318818c2),(1,p 0x318c)] [])
theorem t169931_ok : checkTreeNode 11 72 12 [2,1,0,6,4,0,9,8,7,5] [11] [] t169931 = true := by
  decide +kernel
def t169930 : CertTree := (.conflictDup 5 7 7 10)
theorem t169930_ok : checkTreeNode 11 72 12 [2,1,0,6,4,9,11,8,7,5] [] [] t169930 = true := by
  decide +kernel
def t169929 : CertTree := (.conflictDup 1 3 8 10)
theorem t169929_ok : checkTreeNode 11 72 12 [2,1,11,6,4,9,0,8,7,5] [] [] t169929 = true := by
  decide +kernel
def t169928 : CertTree := (.dual 10000 [(3333,p 0x41ce1c318818c2),(3334,p 0x39ce)] [])
theorem t169928_ok : checkTreeNode 11 72 12 [2,1,0,6,4,9,0,8,7,5] [11] [] t169928 = true := by
  decide +kernel
def t169927 : CertTree := (.conflictDup 3 6 7 10)
theorem t169927_ok : checkTreeNode 11 72 12 [2,1,0,6,4,11,8,9,7,5] [] [] t169927 = true := by
  decide +kernel
def t169926 : CertTree := (.conflictDup 1 3 8 10)
theorem t169926_ok : checkTreeNode 11 72 12 [2,1,11,6,4,0,8,9,7,5] [] [] t169926 = true := by
  decide +kernel
def t169925 : CertTree := (.dual 10003 [(1429,p 0x3c731439882c418820c2),(1428,p 0x318c)] [])
theorem t169925_ok : checkTreeNode 11 72 12 [2,1,0,6,4,0,8,9,7,5] [11] [] t169925 = true := by
  decide +kernel
def t169924 : CertTree := (.conflictDup 3 6 6 8)
theorem t169924_ok : checkTreeNode 11 72 12 [2,1,0,6,4,9,8,11,7,5] [] [] t169924 = true := by
  decide +kernel
def t169923 : CertTree := (.conflictDup 1 3 8 10)
theorem t169923_ok : checkTreeNode 11 72 12 [2,1,11,6,4,9,8,0,7,5] [] [] t169923 = true := by
  decide +kernel
def t169922 : CertTree := (.dual 30 [(1,p 0xa94838a418420a34518828c2),(2,p 0x54a41c420c2c418820c2),(2,p 0x52101c318818c2)] [])
theorem t169922_ok : checkTreeNode 11 72 12 [2,1,0,6,4,9,8,0,7,5] [11] [] t169922 = true := by
  decide +kernel
def t169921 : CertTree := (.conflictDup 5 7 7 10)
theorem t169921_ok : checkTreeNode 11 72 12 [2,1,0,6,4,11,9,7,8,5] [] [] t169921 = true := by
  decide +kernel
def t169920 : CertTree := (.conflictDup 0 4 7 10)
theorem t169920_ok : checkTreeNode 11 72 12 [2,1,11,6,4,0,9,7,8,5] [] [] t169920 = true := by
  decide +kernel
def t169919 : CertTree := (.dual 30 [(1,p 0x548314398834518828c2),(2,p 0x44731431882c418820c2),(2,p 0x1e318a1c318818c2),(1,p 0x318c)] [])
theorem t169919_ok : checkTreeNode 11 72 12 [2,1,0,6,4,0,9,7,8,5] [11] [] t169919 = true := by
  decide +kernel
def t169918 : CertTree := (.conflictDup 3 6 7 10)
theorem t169918_ok : checkTreeNode 11 72 12 [2,1,0,6,4,11,8,7,9,5] [] [] t169918 = true := by
  decide +kernel
def t169917 : CertTree := (.conflictDup 0 3 8 10)
theorem t169917_ok : checkTreeNode 11 72 12 [2,1,11,6,4,0,8,7,9,5] [] [] t169917 = true := by
  decide +kernel
def t169916 : CertTree := (.dual 30 [(1,p 0x548314398834518828c2),(2,p 0x44731431882c418820c2),(2,p 0x1e318a1c318818c2),(1,p 0x318c)] [])
theorem t169916_ok : checkTreeNode 11 72 12 [2,1,0,6,4,0,8,7,9,5] [11] [] t169916 = true := by
  decide +kernel
def t169915 : CertTree := (.branch false t197905 [(2,t197906)])
theorem t169915_ok : checkTreeNode 11 72 12 [2,1,0,6,4,9,8,7,11,5] [] [] t169915 = true := by
  dsimp only [t169915, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t197905_ok,t197906_ok]
  decide +kernel
def t169914 : CertTree := (.conflictDup 0 5 5 8)
theorem t169914_ok : checkTreeNode 11 72 12 [2,1,11,6,4,9,8,7,0,5] [] [] t169914 = true := by
  decide +kernel
def t169913 : CertTree := (.dual 30 [(1,p 0xa94940a49c524c34518828c2),(2,p 0x54a4a0524e2c418820c2),(2,p 0x2a52501c318818c2),(1,p 0x5252)] [])
theorem t169913_ok : checkTreeNode 11 72 12 [2,1,0,6,4,9,8,7,0,5] [11] [] t169913 = true := by
  decide +kernel
def t169912 : CertTree := (.conflictDup 3 6 6 8)
theorem t169912_ok : checkTreeNode 11 72 12 [2,1,0,6,4,8,11,7,9,5] [] [] t169912 = true := by
  decide +kernel
def t169911 : CertTree := (.conflictDup 0 3 8 10)
theorem t169911_ok : checkTreeNode 11 72 12 [2,1,11,6,4,8,0,7,9,5] [] [] t169911 = true := by
  decide +kernel
def t169910 : CertTree := (.dual 30 [(1,p 0xa94730839439c834518828c2),(2,p 0x54839839ca2c418820c2),(2,p 0x1e39cc1c318818c2),(1,p 0x39ce)] [])
theorem t169910_ok : checkTreeNode 11 72 12 [2,1,0,6,4,8,0,7,9,5] [11] [] t169910 = true := by
  decide +kernel
def t169909 : CertTree := (.conflictDup 6 8 8 10)
theorem t169909_ok : checkTreeNode 11 72 12 [2,1,0,6,4,8,9,7,11,5] [] [] t169909 = true := by
  decide +kernel
def t169908 : CertTree := (.conflictDup 0 5 5 8)
theorem t169908_ok : checkTreeNode 11 72 12 [2,1,11,6,4,8,9,7,0,5] [] [] t169908 = true := by
  decide +kernel
def t169907 : CertTree := (.dual 30 [(1,p 0xa94940a49c524c34518828c2),(2,p 0x54a4a0524e2c418820c2),(2,p 0x2a52501c318818c2),(1,p 0x5252)] [])
theorem t169907_ok : checkTreeNode 11 72 12 [2,1,0,6,4,8,9,7,0,5] [11] [] t169907 = true := by
  decide +kernel
def t169906 : CertTree := (.conflictDup 4 7 7 10)
theorem t169906_ok : checkTreeNode 11 72 12 [2,1,0,6,4,11,7,9,8,5] [] [] t169906 = true := by
  decide +kernel
def t169905 : CertTree := (.conflictDup 1 5 7 10)
theorem t169905_ok : checkTreeNode 11 72 12 [2,1,11,6,4,0,7,9,8,5] [] [] t169905 = true := by
  decide +kernel
def t169904 : CertTree := (.dual 30 [(1,p 0x548314398834518828c2),(2,p 0x44731431882c418820c2),(2,p 0x1e318a1c318818c2),(1,p 0x318c)] [])
theorem t169904_ok : checkTreeNode 11 72 12 [2,1,0,6,4,0,7,9,8,5] [11] [] t169904 = true := by
  decide +kernel
def t169903 : CertTree := (.conflictDup 4 7 7 10)
theorem t169903_ok : checkTreeNode 11 72 12 [2,1,0,6,4,11,7,8,9,5] [] [] t169903 = true := by
  decide +kernel
def t169902 : CertTree := (.conflictDup 0 3 8 10)
theorem t169902_ok : checkTreeNode 11 72 12 [2,1,11,6,4,0,7,8,9,5] [] [] t169902 = true := by
  decide +kernel
def t169901 : CertTree := (.dual 30 [(1,p 0x548314398834518828c2),(2,p 0x44731431882c418820c2),(2,p 0x1e318a1c318818c2),(1,p 0x318c)] [])
theorem t169901_ok : checkTreeNode 11 72 12 [2,1,0,6,4,0,7,8,9,5] [11] [] t169901 = true := by
  decide +kernel
def t169900 : CertTree := (.conflictDup 5 7 8 10)
theorem t169900_ok : checkTreeNode 11 72 12 [2,1,0,6,4,9,7,8,11,5] [] [] t169900 = true := by
  decide +kernel
def t169899 : CertTree := (.conflictDup 0 5 5 8)
theorem t169899_ok : checkTreeNode 11 72 12 [2,1,11,6,4,9,7,8,0,5] [] [] t169899 = true := by
  decide +kernel
def t169898 : CertTree := (.dual 30 [(1,p 0xa94940a49c524c34518828c2),(2,p 0x54a4a0524e2c418820c2),(2,p 0x2a52501c318818c2),(1,p 0x5252)] [])
theorem t169898_ok : checkTreeNode 11 72 12 [2,1,0,6,4,9,7,8,0,5] [11] [] t169898 = true := by
  decide +kernel
def t169897 : CertTree := (.conflictDup 3 7 7 10)
theorem t169897_ok : checkTreeNode 11 72 12 [2,1,0,6,4,8,7,11,9,5] [] [] t169897 = true := by
  decide +kernel
def t169896 : CertTree := (.conflictDup 0 3 8 10)
theorem t169896_ok : checkTreeNode 11 72 12 [2,1,11,6,4,8,7,0,9,5] [] [] t169896 = true := by
  decide +kernel
def t169895 : CertTree := (.dual 30 [(1,p 0xa94838a418420a34518828c2),(2,p 0x54a41c420c2c418820c2),(2,p 0x52101c318818c2)] [])
theorem t169895_ok : checkTreeNode 11 72 12 [2,1,0,6,4,8,7,0,9,5] [11] [] t169895 = true := by
  decide +kernel
def t169894 : CertTree := (.conflictDup 6 8 8 10)
theorem t169894_ok : checkTreeNode 11 72 12 [2,1,0,6,4,8,7,9,11,5] [] [] t169894 = true := by
  decide +kernel
def t169893 : CertTree := (.conflictDup 0 5 5 8)
theorem t169893_ok : checkTreeNode 11 72 12 [2,1,11,6,4,8,7,9,0,5] [] [] t169893 = true := by
  decide +kernel
def t169892 : CertTree := (.dual 30 [(1,p 0xa94940a49c524c34518828c2),(2,p 0x54a4a0524e2c418820c2),(2,p 0x2a52501c318818c2),(1,p 0x5252)] [])
theorem t169892_ok : checkTreeNode 11 72 12 [2,1,0,6,4,8,7,9,0,5] [11] [] t169892 = true := by
  decide +kernel
def t169891 : CertTree := (.branch false t197902 [(2,t197903),(7,t197904)])
theorem t169891_ok : checkTreeNode 11 72 12 [2,1,0,6,4,7,9,0,8,5] [] [] t169891 = true := by
  dsimp only [t169891, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t197902_ok,t197903_ok,t197904_ok]
  decide +kernel
def t169890 : CertTree := (.branch false t197899 [(2,t197900),(7,t197901)])
theorem t169890_ok : checkTreeNode 11 72 12 [2,1,0,6,4,7,8,0,9,5] [] [] t169890 = true := by
  dsimp only [t169890, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t197899_ok,t197900_ok,t197901_ok]
  decide +kernel
def t169889 : CertTree := (.advance 7 9 t197898)
theorem t169889_ok : checkTreeNode 11 72 12 [2,1,0,10,4,9,8,7,5,6] [] [] t169889 = true := by
  dsimp only [t169889, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t197898_ok]
  decide +kernel
def t169888 : CertTree := (.advance 8 10 t197897)
theorem t169888_ok : checkTreeNode 11 72 12 [2,1,8,0,4,0,6,10,5,7] [] [] t169888 = true := by
  dsimp only [t169888, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t197897_ok]
  decide +kernel
def t169887 : CertTree := (.advance 8 10 t197896)
theorem t169887_ok : checkTreeNode 11 72 12 [2,1,8,0,4,10,6,0,5,7] [] [] t169887 = true := by
  dsimp only [t169887, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t197896_ok]
  decide +kernel
def t169886 : CertTree := (.branch false t197893 [(3,t197894),(5,t197895)])
theorem t169886_ok : checkTreeNode 11 72 12 [2,1,7,0,4,0,6,11,5,9] [] [] t169886 = true := by
  dsimp only [t169886, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t197893_ok,t197894_ok,t197895_ok]
  decide +kernel
def t169885 : CertTree := (.branch false t197890 [(3,t197891),(7,t197892)])
theorem t169885_ok : checkTreeNode 11 72 12 [2,1,7,0,4,11,6,0,5,9] [] [] t169885 = true := by
  dsimp only [t169885, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t197890_ok,t197891_ok,t197892_ok]
  decide +kernel
def t169884 : CertTree := (.dual 7 [(1,p 0x2a520e4473143988)] [])
theorem t169884_ok : checkTreeNode 11 72 12 [2,1,7,11,4,0,6,0,5,9] [] [] t169884 = true := by
  decide +kernel
def t169883 : CertTree := (.dual 30 [(1,p 0x2a520e54831478c41852082902),(2,p 0x2a520e44731468a41842082102),(2,p 0x52103c63142908),(1,p 0x63182108)] [])
theorem t169883_ok : checkTreeNode 11 72 12 [2,1,7,0,4,0,6,0,5,9] [11] [] t169883 = true := by
  decide +kernel
def t133393 : CertTree := (.branch false t169931 [(2,t169932),(5,t169933)])
theorem t133393_ok : checkTreeNode 11 72 11 [2,1,0,6,4,0,9,8,7,5] [] [] t133393 = true := by
  dsimp only [t133393, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t169931_ok,t169932_ok,t169933_ok]
  decide +kernel
def t133392 : CertTree := (.branch false t169928 [(2,t169929),(6,t169930)])
theorem t133392_ok : checkTreeNode 11 72 11 [2,1,0,6,4,9,0,8,7,5] [] [] t133392 = true := by
  dsimp only [t133392, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t169928_ok,t169929_ok,t169930_ok]
  decide +kernel
def t133391 : CertTree := (.branch false t169925 [(2,t169926),(5,t169927)])
theorem t133391_ok : checkTreeNode 11 72 11 [2,1,0,6,4,0,8,9,7,5] [] [] t133391 = true := by
  dsimp only [t133391, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t169925_ok,t169926_ok,t169927_ok]
  decide +kernel
def t133390 : CertTree := (.branch false t169922 [(2,t169923),(7,t169924)])
theorem t133390_ok : checkTreeNode 11 72 11 [2,1,0,6,4,9,8,0,7,5] [] [] t133390 = true := by
  dsimp only [t133390, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t169922_ok,t169923_ok,t169924_ok]
  decide +kernel
def t133389 : CertTree := (.branch false t169919 [(2,t169920),(5,t169921)])
theorem t133389_ok : checkTreeNode 11 72 11 [2,1,0,6,4,0,9,7,8,5] [] [] t133389 = true := by
  dsimp only [t133389, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t169919_ok,t169920_ok,t169921_ok]
  decide +kernel
def t133388 : CertTree := (.branch false t169916 [(2,t169917),(5,t169918)])
theorem t133388_ok : checkTreeNode 11 72 11 [2,1,0,6,4,0,8,7,9,5] [] [] t133388 = true := by
  dsimp only [t133388, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t169916_ok,t169917_ok,t169918_ok]
  decide +kernel
def t133387 : CertTree := (.branch false t169913 [(2,t169914),(8,t169915)])
theorem t133387_ok : checkTreeNode 11 72 11 [2,1,0,6,4,9,8,7,0,5] [] [] t133387 = true := by
  dsimp only [t133387, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t169913_ok,t169914_ok,t169915_ok]
  decide +kernel
def t133386 : CertTree := (.branch false t169910 [(2,t169911),(6,t169912)])
theorem t133386_ok : checkTreeNode 11 72 11 [2,1,0,6,4,8,0,7,9,5] [] [] t133386 = true := by
  dsimp only [t133386, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t169910_ok,t169911_ok,t169912_ok]
  decide +kernel
def t133385 : CertTree := (.branch false t169907 [(2,t169908),(8,t169909)])
theorem t133385_ok : checkTreeNode 11 72 11 [2,1,0,6,4,8,9,7,0,5] [] [] t133385 = true := by
  dsimp only [t133385, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t169907_ok,t169908_ok,t169909_ok]
  decide +kernel
def t133384 : CertTree := (.branch false t169904 [(2,t169905),(5,t169906)])
theorem t133384_ok : checkTreeNode 11 72 11 [2,1,0,6,4,0,7,9,8,5] [] [] t133384 = true := by
  dsimp only [t133384, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t169904_ok,t169905_ok,t169906_ok]
  decide +kernel
def t133383 : CertTree := (.branch false t169901 [(2,t169902),(5,t169903)])
theorem t133383_ok : checkTreeNode 11 72 11 [2,1,0,6,4,0,7,8,9,5] [] [] t133383 = true := by
  dsimp only [t133383, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t169901_ok,t169902_ok,t169903_ok]
  decide +kernel
def t133382 : CertTree := (.branch false t169898 [(2,t169899),(8,t169900)])
theorem t133382_ok : checkTreeNode 11 72 11 [2,1,0,6,4,9,7,8,0,5] [] [] t133382 = true := by
  dsimp only [t133382, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t169898_ok,t169899_ok,t169900_ok]
  decide +kernel
def t133381 : CertTree := (.branch false t169895 [(2,t169896),(7,t169897)])
theorem t133381_ok : checkTreeNode 11 72 11 [2,1,0,6,4,8,7,0,9,5] [] [] t133381 = true := by
  dsimp only [t133381, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t169895_ok,t169896_ok,t169897_ok]
  decide +kernel
def t133380 : CertTree := (.branch false t169892 [(2,t169893),(8,t169894)])
theorem t133380_ok : checkTreeNode 11 72 11 [2,1,0,6,4,8,7,9,0,5] [] [] t133380 = true := by
  dsimp only [t133380, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t169892_ok,t169893_ok,t169894_ok]
  decide +kernel
def t133379 : CertTree := (.advance 4 6 t169891)
theorem t133379_ok : checkTreeNode 11 72 11 [2,1,0,6,4,7,9,0,8,5] [] [] t133379 = true := by
  dsimp only [t133379, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t169891_ok]
  decide +kernel
def t133378 : CertTree := (.advance 4 6 t169890)
theorem t133378_ok : checkTreeNode 11 72 11 [2,1,0,6,4,7,8,0,9,5] [] [] t133378 = true := by
  dsimp only [t133378, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t169890_ok]
  decide +kernel
def t133377 : CertTree := (.advance 8 10 t169889)
theorem t133377_ok : checkTreeNode 11 72 11 [2,1,0,10,4,9,8,7,5,6] [] [] t133377 = true := by
  dsimp only [t133377, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t169889_ok]
  decide +kernel
def t133376 : CertTree := (.conflictDup 1 3 8 10)
theorem t133376_ok : checkTreeNode 11 72 11 [2,1,10,0,4,9,8,7,5,6] [] [] t133376 = true := by
  decide +kernel
def t133375 : CertTree := (.dual 30 [(1,p 0xf34518828c2),(2,p 0xd2c418820c2),(2,p 0xb1c318818c2),(1,p 0x2108)] [])
theorem t133375_ok : checkTreeNode 11 72 11 [2,1,0,0,4,9,8,7,5,6] [10] [] t133375 = true := by
  decide +kernel
def t133374 : CertTree := (.conflictDup 5 7 7 10)
theorem t133374_ok : checkTreeNode 11 72 11 [2,1,0,9,4,10,8,7,5,6] [] [] t133374 = true := by
  decide +kernel
def t133373 : CertTree := (.conflictDup 1 3 8 10)
theorem t133373_ok : checkTreeNode 11 72 11 [2,1,10,9,4,0,8,7,5,6] [] [] t133373 = true := by
  decide +kernel
def t133372 : CertTree := (.dual 30 [(1,p 0x548314398834518828c2),(2,p 0x44731431882c418820c2),(2,p 0x1e318a1c318818c2),(1,p 0x318c)] [])
theorem t133372_ok : checkTreeNode 11 72 11 [2,1,0,9,4,0,8,7,5,6] [10] [] t133372 = true := by
  decide +kernel
def t133371 : CertTree := (.conflictDup 3 5 7 9)
theorem t133371_ok : checkTreeNode 11 72 11 [2,1,0,10,4,8,7,9,5,6] [] [] t133371 = true := by
  decide +kernel
def t133370 : CertTree := (.conflictDup 1 3 8 10)
theorem t133370_ok : checkTreeNode 11 72 11 [2,1,10,0,4,8,7,9,5,6] [] [] t133370 = true := by
  decide +kernel
def t133369 : CertTree := (.dual 30 [(1,p 0xf34518828c2),(2,p 0xd2c418820c2),(2,p 0xb1c318818c2),(1,p 0x2108)] [])
theorem t133369_ok : checkTreeNode 11 72 11 [2,1,0,0,4,8,7,9,5,6] [10] [] t133369 = true := by
  decide +kernel
def t133368 : CertTree := (.conflictDup 3 6 7 10)
theorem t133368_ok : checkTreeNode 11 72 11 [2,1,0,9,4,8,7,10,5,6] [] [] t133368 = true := by
  decide +kernel
def t133367 : CertTree := (.conflictDup 1 3 8 10)
theorem t133367_ok : checkTreeNode 11 72 11 [2,1,10,9,4,8,7,0,5,6] [] [] t133367 = true := by
  decide +kernel
def t133366 : CertTree := (.dual 30 [(1,p 0xa94838a418420a34518828c2),(2,p 0x54a41c420c2c418820c2),(2,p 0x52101c318818c2)] [])
theorem t133366_ok : checkTreeNode 11 72 11 [2,1,0,9,4,8,7,0,5,6] [10] [] t133366 = true := by
  decide +kernel
def t133365 : CertTree := (.conflictDup 4 6 7 9)
theorem t133365_ok : checkTreeNode 11 72 11 [2,1,0,8,4,10,7,9,5,6] [] [] t133365 = true := by
  decide +kernel
def t133364 : CertTree := (.conflictDup 1 3 8 10)
theorem t133364_ok : checkTreeNode 11 72 11 [2,1,10,8,4,0,7,9,5,6] [] [] t133364 = true := by
  decide +kernel
def t133363 : CertTree := (.dual 30 [(1,p 0x548314398834518828c2),(2,p 0x44731431882c418820c2),(2,p 0x1e318a1c318818c2),(1,p 0x318c)] [])
theorem t133363_ok : checkTreeNode 11 72 11 [2,1,0,8,4,0,7,9,5,6] [10] [] t133363 = true := by
  decide +kernel
def t133362 : CertTree := (.conflictDup 3 6 7 10)
theorem t133362_ok : checkTreeNode 11 72 11 [2,1,0,8,4,9,7,10,5,6] [] [] t133362 = true := by
  decide +kernel
def t133361 : CertTree := (.conflictDup 1 3 8 10)
theorem t133361_ok : checkTreeNode 11 72 11 [2,1,10,8,4,9,7,0,5,6] [] [] t133361 = true := by
  decide +kernel
def t133360 : CertTree := (.dual 30 [(1,p 0xa94838a418420a34518828c2),(2,p 0x54a41c420c2c418820c2),(2,p 0x52101c318818c2)] [])
theorem t133360_ok : checkTreeNode 11 72 11 [2,1,0,8,4,9,7,0,5,6] [10] [] t133360 = true := by
  decide +kernel
def t133359 : CertTree := (.conflictDup 3 5 6 8)
theorem t133359_ok : checkTreeNode 11 72 11 [2,1,0,10,4,9,8,6,5,7] [] [] t133359 = true := by
  decide +kernel
def t133358 : CertTree := (.conflictDup 1 3 7 9)
theorem t133358_ok : checkTreeNode 11 72 11 [2,1,10,0,4,9,8,6,5,7] [] [] t133358 = true := by
  decide +kernel
def t133357 : CertTree := (.dual 30 [(1,p 0xf34518828c2),(2,p 0xd2c418820c2),(2,p 0xb1c318818c2),(1,p 0x2108)] [])
theorem t133357_ok : checkTreeNode 11 72 11 [2,1,0,0,4,9,8,6,5,7] [10] [] t133357 = true := by
  decide +kernel
def t133356 : CertTree := (.conflictDup 5 7 7 10)
theorem t133356_ok : checkTreeNode 11 72 11 [2,1,0,9,4,10,8,6,5,7] [] [] t133356 = true := by
  decide +kernel
def t133355 : CertTree := (.conflictDup 1 3 7 9)
theorem t133355_ok : checkTreeNode 11 72 11 [2,1,10,9,4,0,8,6,5,7] [] [] t133355 = true := by
  decide +kernel
def t133354 : CertTree := (.dual 30 [(1,p 0x548314398834518828c2),(2,p 0x44731431882c418820c2),(2,p 0x1e318a1c318818c2),(1,p 0x318c)] [])
theorem t133354_ok : checkTreeNode 11 72 11 [2,1,0,9,4,0,8,6,5,7] [10] [] t133354 = true := by
  decide +kernel
def t133353 : CertTree := (.advance 0 3 t169888)
theorem t133353_ok : checkTreeNode 11 72 11 [2,1,8,0,4,0,6,10,5,7] [] [] t133353 = true := by
  dsimp only [t133353, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t169888_ok]
  decide +kernel
def t133352 : CertTree := (.advance 0 3 t169887)
theorem t133352_ok : checkTreeNode 11 72 11 [2,1,8,0,4,10,6,0,5,7] [] [] t133352 = true := by
  dsimp only [t133352, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t169887_ok]
  decide +kernel
def t133351 : CertTree := (.dual 10002 [(1667,p 0x1529071e398a),(3333,p 0x318c)] [])
theorem t133351_ok : checkTreeNode 11 72 11 [2,1,8,10,4,0,6,0,5,7] [] [] t133351 = true := by
  decide +kernel
def t133350 : CertTree := (.dual 30 [(1,p 0x2a520e54831478c41852082902),(2,p 0x2a520e44731468a41842082102),(2,p 0x52103c63142908),(1,p 0x63182108)] [])
theorem t133350_ok : checkTreeNode 11 72 11 [2,1,8,0,4,0,6,0,5,7] [10] [] t133350 = true := by
  decide +kernel
def t133349 : CertTree := (.conflictDup 4 6 7 9)
theorem t133349_ok : checkTreeNode 11 72 11 [2,1,0,7,4,10,6,9,5,8] [] [] t133349 = true := by
  decide +kernel
def t133348 : CertTree := (.conflictDup 0 3 8 10)
theorem t133348_ok : checkTreeNode 11 72 11 [2,1,10,7,4,0,6,9,5,8] [] [] t133348 = true := by
  decide +kernel
def t133347 : CertTree := (.dual 30 [(1,p 0x548314398834518828c2),(2,p 0x44731431882c418820c2),(2,p 0x1e318a1c318818c2),(1,p 0x318c)] [])
theorem t133347_ok : checkTreeNode 11 72 11 [2,1,0,7,4,0,6,9,5,8] [10] [] t133347 = true := by
  decide +kernel
def t133346 : CertTree := (.branch false t169883 [(3,t169884),(5,t169885),(7,t169886)])
theorem t133346_ok : checkTreeNode 11 72 11 [2,1,7,0,4,0,6,0,5,9] [] [] t133346 = true := by
  dsimp only [t133346, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t169883_ok,t169884_ok,t169885_ok,t169886_ok]
  decide +kernel
def t93802 : CertTree := (.advance 3 5 t133393)
theorem t93802_ok : checkTreeNode 11 72 10 [2,1,0,6,4,0,9,8,7,5] [] [] t93802 = true := by
  dsimp only [t93802, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t133393_ok]
  decide +kernel
def t93801 : CertTree := (.advance 3 5 t133392)
theorem t93801_ok : checkTreeNode 11 72 10 [2,1,0,6,4,9,0,8,7,5] [] [] t93801 = true := by
  dsimp only [t93801, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t133392_ok]
  decide +kernel
def t93800 : CertTree := (.conflictDup 0 3 8 10)
theorem t93800_ok : checkTreeNode 11 72 10 [2,1,9,6,4,0,0,8,7,5] [] [] t93800 = true := by
  decide +kernel
def t93799 : CertTree := (.dual 30 [(1,p 0x15548314398834518828c2),(2,p 0x1544731431882c418820c2),(2,p 0x79e318a1c318818c2),(1,p 0x1e318c)] [])
theorem t93799_ok : checkTreeNode 11 72 10 [2,1,0,6,4,0,0,8,7,5] [9] [] t93799 = true := by
  decide +kernel
def t93798 : CertTree := (.advance 3 5 t133391)
theorem t93798_ok : checkTreeNode 11 72 10 [2,1,0,6,4,0,8,9,7,5] [] [] t93798 = true := by
  dsimp only [t93798, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t133391_ok]
  decide +kernel
def t93797 : CertTree := (.advance 3 5 t133390)
theorem t93797_ok : checkTreeNode 11 72 10 [2,1,0,6,4,9,8,0,7,5] [] [] t93797 = true := by
  dsimp only [t93797, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t133390_ok]
  decide +kernel
def t93796 : CertTree := (.conflictDup 0 3 8 10)
theorem t93796_ok : checkTreeNode 11 72 10 [2,1,9,6,4,0,8,0,7,5] [] [] t93796 = true := by
  decide +kernel
def t93795 : CertTree := (.dual 7 [(1,p 0x2a520e44731439882c418820c2)] [])
theorem t93795_ok : checkTreeNode 11 72 10 [2,1,0,6,4,0,8,0,7,5] [9] [] t93795 = true := by
  decide +kernel
def t93794 : CertTree := (.advance 3 5 t133389)
theorem t93794_ok : checkTreeNode 11 72 10 [2,1,0,6,4,0,9,7,8,5] [] [] t93794 = true := by
  dsimp only [t93794, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t133389_ok]
  decide +kernel
def t93793 : CertTree := (.conflictDup 4 6 8 10)
theorem t93793_ok : checkTreeNode 11 72 10 [2,1,0,6,4,9,0,7,8,5] [] [] t93793 = true := by
  decide +kernel
def t93792 : CertTree := (.conflictDup 1 5 7 10)
theorem t93792_ok : checkTreeNode 11 72 10 [2,1,9,6,4,0,0,7,8,5] [] [] t93792 = true := by
  decide +kernel
def t93791 : CertTree := (.dual 30 [(1,p 0x15548314398834518828c2),(2,p 0x1544731431882c418820c2),(2,p 0x79e318a1c318818c2),(1,p 0x1e318c)] [])
theorem t93791_ok : checkTreeNode 11 72 10 [2,1,0,6,4,0,0,7,8,5] [9] [] t93791 = true := by
  decide +kernel
def t93790 : CertTree := (.advance 3 5 t133388)
theorem t93790_ok : checkTreeNode 11 72 10 [2,1,0,6,4,0,8,7,9,5] [] [] t93790 = true := by
  dsimp only [t93790, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t133388_ok]
  decide +kernel
def t93789 : CertTree := (.advance 3 5 t133387)
theorem t93789_ok : checkTreeNode 11 72 10 [2,1,0,6,4,9,8,7,0,5] [] [] t93789 = true := by
  dsimp only [t93789, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t133387_ok]
  decide +kernel
def t93788 : CertTree := (.conflictDup 2 4 6 8)
theorem t93788_ok : checkTreeNode 11 72 10 [2,1,9,6,4,0,8,7,0,5] [] [] t93788 = true := by
  decide +kernel
def t93787 : CertTree := (.dual 30 [(1,p 0x54a4a0524e548314398834518828c2),(2,p 0x54a4a0524e44731431882c418820c2),(2,p 0x1529281e318a1c318818c2),(1,p 0xa4a4318c)] [])
theorem t93787_ok : checkTreeNode 11 72 10 [2,1,0,6,4,0,8,7,0,5] [9] [] t93787 = true := by
  decide +kernel
def t93786 : CertTree := (.advance 3 5 t133386)
theorem t93786_ok : checkTreeNode 11 72 10 [2,1,0,6,4,8,0,7,9,5] [] [] t93786 = true := by
  dsimp only [t93786, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t133386_ok]
  decide +kernel
def t93785 : CertTree := (.advance 3 5 t133385)
theorem t93785_ok : checkTreeNode 11 72 10 [2,1,0,6,4,8,9,7,0,5] [] [] t93785 = true := by
  dsimp only [t93785, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t133385_ok]
  decide +kernel
def t93784 : CertTree := (.conflictDup 0 3 4 6)
theorem t93784_ok : checkTreeNode 11 72 10 [2,1,9,6,4,8,0,7,0,5] [] [] t93784 = true := by
  decide +kernel
def t93783 : CertTree := (.dual 30 [(1,p 0x54a4a0a94730839439c834518828c2),(2,p 0x2a525054839839ca2c418820c2),(2,p 0x1529281e39cc1c318818c2),(1,p 0xa4a439ce)] [])
theorem t93783_ok : checkTreeNode 11 72 10 [2,1,0,6,4,8,0,7,0,5] [9] [] t93783 = true := by
  decide +kernel
def t93782 : CertTree := (.advance 3 5 t133384)
theorem t93782_ok : checkTreeNode 11 72 10 [2,1,0,6,4,0,7,9,8,5] [] [] t93782 = true := by
  dsimp only [t93782, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t133384_ok]
  decide +kernel
def t93781 : CertTree := (.conflictDup 4 6 8 10)
theorem t93781_ok : checkTreeNode 11 72 10 [2,1,0,6,4,9,7,0,8,5] [] [] t93781 = true := by
  decide +kernel
def t93780 : CertTree := (.conflictDup 1 3 3 5)
theorem t93780_ok : checkTreeNode 11 72 10 [2,1,9,6,4,0,7,0,8,5] [] [] t93780 = true := by
  decide +kernel
def t93779 : CertTree := (.dual 30 [(1,p 0x2a520e548314398834518828c2),(2,p 0x2a520e44731431882c418820c2),(2,p 0x29081e318a1c318818c2),(1,p 0x318c)] [])
theorem t93779_ok : checkTreeNode 11 72 10 [2,1,0,6,4,0,7,0,8,5] [9] [] t93779 = true := by
  decide +kernel
def t93778 : CertTree := (.advance 3 5 t133383)
theorem t93778_ok : checkTreeNode 11 72 10 [2,1,0,6,4,0,7,8,9,5] [] [] t93778 = true := by
  dsimp only [t93778, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t133383_ok]
  decide +kernel
def t93777 : CertTree := (.advance 3 5 t133382)
theorem t93777_ok : checkTreeNode 11 72 10 [2,1,0,6,4,9,7,8,0,5] [] [] t93777 = true := by
  dsimp only [t93777, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t133382_ok]
  decide +kernel
def t93776 : CertTree := (.conflictDup 2 4 6 8)
theorem t93776_ok : checkTreeNode 11 72 10 [2,1,9,6,4,0,7,8,0,5] [] [] t93776 = true := by
  decide +kernel
def t93775 : CertTree := (.dual 30 [(1,p 0x54a4a0524e548314398834518828c2),(2,p 0x54a4a0524e44731431882c418820c2),(2,p 0x1529281e318a1c318818c2),(1,p 0xa4a4318c)] [])
theorem t93775_ok : checkTreeNode 11 72 10 [2,1,0,6,4,0,7,8,0,5] [9] [] t93775 = true := by
  decide +kernel
def t93774 : CertTree := (.advance 3 5 t133381)
theorem t93774_ok : checkTreeNode 11 72 10 [2,1,0,6,4,8,7,0,9,5] [] [] t93774 = true := by
  dsimp only [t93774, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t133381_ok]
  decide +kernel
def t93773 : CertTree := (.advance 3 5 t133380)
theorem t93773_ok : checkTreeNode 11 72 10 [2,1,0,6,4,8,7,9,0,5] [] [] t93773 = true := by
  dsimp only [t93773, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t133380_ok]
  decide +kernel
def t93772 : CertTree := (.conflictDup 2 4 5 7)
theorem t93772_ok : checkTreeNode 11 72 10 [2,1,9,6,4,8,7,0,0,5] [] [] t93772 = true := by
  decide +kernel
def t93771 : CertTree := (.dual 30 [(1,p 0x2aa94838a418420a34518828c2),(2,p 0x1554a41c420c2c418820c2),(2,p 0x2a52101c318818c2),(1,p 0x5252)] [])
theorem t93771_ok : checkTreeNode 11 72 10 [2,1,0,6,4,8,7,0,0,5] [9] [] t93771 = true := by
  decide +kernel
def t93770 : CertTree := (.conflictDup 3 6 7 9)
theorem t93770_ok : checkTreeNode 11 72 10 [2,1,0,6,4,7,0,9,8,5] [] [] t93770 = true := by
  decide +kernel
def t93769 : CertTree := (.advance 3 5 t133379)
theorem t93769_ok : checkTreeNode 11 72 10 [2,1,0,6,4,7,9,0,8,5] [] [] t93769 = true := by
  dsimp only [t93769, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t133379_ok]
  decide +kernel
def t93768 : CertTree := (.conflictDup 1 3 3 5)
theorem t93768_ok : checkTreeNode 11 72 10 [2,1,9,6,4,7,0,0,8,5] [] [] t93768 = true := by
  decide +kernel
def t93767 : CertTree := (.dual 30 [(1,p 0x2aa94730839439c834518828c2),(2,p 0x1554839839ca2c418820c2),(2,p 0xa9e39cc1c318818c2),(1,p 0x39ce)] [])
theorem t93767_ok : checkTreeNode 11 72 10 [2,1,0,6,4,7,0,0,8,5] [9] [] t93767 = true := by
  decide +kernel
def t93766 : CertTree := (.conflictDup 3 6 7 9)
theorem t93766_ok : checkTreeNode 11 72 10 [2,1,0,6,4,7,0,8,9,5] [] [] t93766 = true := by
  decide +kernel
def t93765 : CertTree := (.conflictDup 3 6 6 8)
theorem t93765_ok : checkTreeNode 11 72 10 [2,1,0,6,4,7,9,8,0,5] [] [] t93765 = true := by
  decide +kernel
def t93764 : CertTree := (.conflictDup 1 3 3 5)
theorem t93764_ok : checkTreeNode 11 72 10 [2,1,9,6,4,7,0,8,0,5] [] [] t93764 = true := by
  decide +kernel
def t93763 : CertTree := (.dual 30 [(1,p 0x54a4a0a94730839439c834518828c2),(2,p 0x2a525054839839ca2c418820c2),(2,p 0x1529281e39cc1c318818c2),(1,p 0xa4a439ce)] [])
theorem t93763_ok : checkTreeNode 11 72 10 [2,1,0,6,4,7,0,8,0,5] [9] [] t93763 = true := by
  decide +kernel
def t93762 : CertTree := (.advance 3 5 t133378)
theorem t93762_ok : checkTreeNode 11 72 10 [2,1,0,6,4,7,8,0,9,5] [] [] t93762 = true := by
  dsimp only [t93762, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t133378_ok]
  decide +kernel
def t93761 : CertTree := (.conflictDup 3 6 6 8)
theorem t93761_ok : checkTreeNode 11 72 10 [2,1,0,6,4,7,8,9,0,5] [] [] t93761 = true := by
  decide +kernel
def t93760 : CertTree := (.conflictDup 2 4 5 7)
theorem t93760_ok : checkTreeNode 11 72 10 [2,1,9,6,4,7,8,0,0,5] [] [] t93760 = true := by
  decide +kernel
def t93759 : CertTree := (.dual 30 [(1,p 0x2aa94838a418420a34518828c2),(2,p 0x1554a41c420c2c418820c2),(2,p 0x2a52101c318818c2),(1,p 0x5252)] [])
theorem t93759_ok : checkTreeNode 11 72 10 [2,1,0,6,4,7,8,0,0,5] [9] [] t93759 = true := by
  decide +kernel
def t93758 : CertTree := (.branch false t133375 [(2,t133376),(3,t133377)])
theorem t93758_ok : checkTreeNode 11 72 10 [2,1,0,0,4,9,8,7,5,6] [] [] t93758 = true := by
  dsimp only [t93758, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t133375_ok,t133376_ok,t133377_ok]
  decide +kernel
def t93757 : CertTree := (.branch false t133372 [(2,t133373),(5,t133374)])
theorem t93757_ok : checkTreeNode 11 72 10 [2,1,0,9,4,0,8,7,5,6] [] [] t93757 = true := by
  dsimp only [t93757, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t133372_ok,t133373_ok,t133374_ok]
  decide +kernel
def t93756 : CertTree := (.conflictDup 0 3 7 9)
theorem t93756_ok : checkTreeNode 11 72 10 [2,1,9,0,4,0,8,7,5,6] [] [] t93756 = true := by
  decide +kernel
def t93755 : CertTree := (.dual 30 [(1,p 0xa90628f34518828c2),(2,p 0x88e628d2c418820c2),(2,p 0x78c628b1c318818c2),(1,p 0x63182108)] [])
theorem t93755_ok : checkTreeNode 11 72 10 [2,1,0,0,4,0,8,7,5,6] [9] [] t93755 = true := by
  decide +kernel
def t93754 : CertTree := (.conflictDup 4 6 7 9)
theorem t93754_ok : checkTreeNode 11 72 10 [2,1,0,0,4,9,7,8,5,6] [] [] t93754 = true := by
  decide +kernel
def t93753 : CertTree := (.conflictDup 3 5 7 9)
theorem t93753_ok : checkTreeNode 11 72 10 [2,1,0,9,4,0,7,8,5,6] [] [] t93753 = true := by
  decide +kernel
def t93752 : CertTree := (.dual 1 [(1,p 0x63182108)] [])
theorem t93752_ok : checkTreeNode 11 72 10 [2,1,9,0,4,0,7,8,5,6] [] [] t93752 = true := by
  decide +kernel
def t93751 : CertTree := (.dual 30 [(1,p 0xa90628f34518828c2),(2,p 0x88e628d2c418820c2),(2,p 0x78c628b1c318818c2),(1,p 0x63182108)] [])
theorem t93751_ok : checkTreeNode 11 72 10 [2,1,0,0,4,0,7,8,5,6] [9] [] t93751 = true := by
  decide +kernel
def t93750 : CertTree := (.branch false t133369 [(2,t133370),(3,t133371)])
theorem t93750_ok : checkTreeNode 11 72 10 [2,1,0,0,4,8,7,9,5,6] [] [] t93750 = true := by
  dsimp only [t93750, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t133369_ok,t133370_ok,t133371_ok]
  decide +kernel
def t93749 : CertTree := (.branch false t133366 [(2,t133367),(7,t133368)])
theorem t93749_ok : checkTreeNode 11 72 10 [2,1,0,9,4,8,7,0,5,6] [] [] t93749 = true := by
  dsimp only [t93749, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t133366_ok,t133367_ok,t133368_ok]
  decide +kernel
def t93748 : CertTree := (.conflictDup 0 3 4 6)
theorem t93748_ok : checkTreeNode 11 72 10 [2,1,9,0,4,8,7,0,5,6] [] [] t93748 = true := by
  decide +kernel
def t93747 : CertTree := (.dual 30 [(1,p 0x2a520e290610828f34518828c2),(2,p 0x15290710830d2c418820c2),(2,p 0x14840b1c318818c2),(1,p 0x2108)] [])
theorem t93747_ok : checkTreeNode 11 72 10 [2,1,0,0,4,8,7,0,5,6] [9] [] t93747 = true := by
  decide +kernel
def t93746 : CertTree := (.branch false t133363 [(2,t133364),(5,t133365)])
theorem t93746_ok : checkTreeNode 11 72 10 [2,1,0,8,4,0,7,9,5,6] [] [] t93746 = true := by
  dsimp only [t93746, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t133363_ok,t133364_ok,t133365_ok]
  decide +kernel
def t93745 : CertTree := (.branch false t133360 [(2,t133361),(7,t133362)])
theorem t93745_ok : checkTreeNode 11 72 10 [2,1,0,8,4,9,7,0,5,6] [] [] t93745 = true := by
  dsimp only [t93745, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t133360_ok,t133361_ok,t133362_ok]
  decide +kernel
def t93744 : CertTree := (.conflictDup 0 3 3 5)
theorem t93744_ok : checkTreeNode 11 72 10 [2,1,9,8,4,0,7,0,5,6] [] [] t93744 = true := by
  decide +kernel
def t93743 : CertTree := (.dual 30 [(1,p 0x2a520e548314398834518828c2),(2,p 0x2a520e44731431882c418820c2),(2,p 0x29081e318a1c318818c2),(1,p 0x318c)] [])
theorem t93743_ok : checkTreeNode 11 72 10 [2,1,0,8,4,0,7,0,5,6] [9] [] t93743 = true := by
  decide +kernel
def t93742 : CertTree := (.branch false t133357 [(2,t133358),(3,t133359)])
theorem t93742_ok : checkTreeNode 11 72 10 [2,1,0,0,4,9,8,6,5,7] [] [] t93742 = true := by
  dsimp only [t93742, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t133357_ok,t133358_ok,t133359_ok]
  decide +kernel
def t93741 : CertTree := (.branch false t133354 [(2,t133355),(5,t133356)])
theorem t93741_ok : checkTreeNode 11 72 10 [2,1,0,9,4,0,8,6,5,7] [] [] t93741 = true := by
  dsimp only [t93741, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t133354_ok,t133355_ok,t133356_ok]
  decide +kernel
def t93740 : CertTree := (.conflictDup 0 3 8 10)
theorem t93740_ok : checkTreeNode 11 72 10 [2,1,9,0,4,0,8,6,5,7] [] [] t93740 = true := by
  decide +kernel
def t93739 : CertTree := (.dual 30 [(1,p 0xa90628f34518828c2),(2,p 0x88e628d2c418820c2),(2,p 0x78c628b1c318818c2),(1,p 0x63182108)] [])
theorem t93739_ok : checkTreeNode 11 72 10 [2,1,0,0,4,0,8,6,5,7] [9] [] t93739 = true := by
  decide +kernel
def t93738 : CertTree := (.conflictDup 4 6 7 9)
theorem t93738_ok : checkTreeNode 11 72 10 [2,1,0,0,4,9,6,8,5,7] [] [] t93738 = true := by
  decide +kernel
def t93737 : CertTree := (.conflictDup 3 5 7 9)
theorem t93737_ok : checkTreeNode 11 72 10 [2,1,0,9,4,0,6,8,5,7] [] [] t93737 = true := by
  decide +kernel
def t93736 : CertTree := (.conflictDup 0 3 8 10)
theorem t93736_ok : checkTreeNode 11 72 10 [2,1,9,0,4,0,6,8,5,7] [] [] t93736 = true := by
  decide +kernel
def t93735 : CertTree := (.dual 30 [(1,p 0xa90628f34518828c2),(2,p 0x88e628d2c418820c2),(2,p 0x78c628b1c318818c2),(1,p 0x63182108)] [])
theorem t93735_ok : checkTreeNode 11 72 10 [2,1,0,0,4,0,6,8,5,7] [9] [] t93735 = true := by
  decide +kernel
def t93734 : CertTree := (.branch false t133350 [(3,t133351),(5,t133352),(7,t133353)])
theorem t93734_ok : checkTreeNode 11 72 10 [2,1,8,0,4,0,6,0,5,7] [] [] t93734 = true := by
  dsimp only [t93734, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t133350_ok,t133351_ok,t133352_ok,t133353_ok]
  decide +kernel
def t93733 : CertTree := (.branch false t133347 [(2,t133348),(5,t133349)])
theorem t93733_ok : checkTreeNode 11 72 10 [2,1,0,7,4,0,6,9,5,8] [] [] t93733 = true := by
  dsimp only [t93733, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t133347_ok,t133348_ok,t133349_ok]
  decide +kernel
def t93732 : CertTree := (.conflictDup 4 6 8 10)
theorem t93732_ok : checkTreeNode 11 72 10 [2,1,0,7,4,9,6,0,5,8] [] [] t93732 = true := by
  decide +kernel
def t93731 : CertTree := (.dual 30 [(1,p 0x54a41ca9062873103186),(2,p 0x2a520e4473143188),(2,p 0x29081e318a),(1,p 0x318c)] [])
theorem t93731_ok : checkTreeNode 11 72 10 [2,1,9,7,4,0,6,0,5,8] [] [] t93731 = true := by
  decide +kernel
def t93730 : CertTree := (.dual 30 [(1,p 0x2a520e548314398834518828c2),(2,p 0x2a520e44731431882c418820c2),(2,p 0x29081e318a1c318818c2),(1,p 0x318c)] [])
theorem t93730_ok : checkTreeNode 11 72 10 [2,1,0,7,4,0,6,0,5,8] [9] [] t93730 = true := by
  decide +kernel
def t93729 : CertTree := (.advance 0 3 t133346)
theorem t93729_ok : checkTreeNode 11 72 10 [2,1,7,0,4,0,6,0,5,9] [] [] t93729 = true := by
  dsimp only [t93729, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t133346_ok]
  decide +kernel
def t93728 : CertTree := (.dual 10000 [(1111,p 0xa94a48a520528e4c831468a41852082902),(1111,p 0xa528318c),(4445,p 0x5294)] [])
theorem t93728_ok : checkTreeNode 11 72 10 [2,1,7,0,4,0,6,9,5,0] [] [] t93728 = true := by
  decide +kernel
def t93727 : CertTree := (.dual 16 [(1,p 0xa94a495290712830941478c41862082902),(2,p 0x2a52924c841c2908),(8,p 0x5294)] [])
theorem t93727_ok : checkTreeNode 11 72 10 [2,1,7,0,4,9,6,0,5,0] [] [] t93727 = true := by
  decide +kernel
def t93726 : CertTree := (.dual 30 [(1,p 0x2a529254a41ca9062873103186),(2,p 0x1529492a520e4473143188),(2,p 0x2a529229081e318a),(1,p 0x54a524318c),(9,p 0x5294)] [])
theorem t93726_ok : checkTreeNode 11 72 10 [2,1,7,9,4,0,6,0,5,0] [] [] t93726 = true := by
  decide +kernel
def t93725 : CertTree := (.dual 30 [(1,p 0x1529492a520e54831478c41852082902),(2,p 0x1529492a520e44731468a41842082102),(2,p 0x54a52452103c63142908),(1,p 0xa94a4863182108),(9,p 0x5294)] [])
theorem t93725_ok : checkTreeNode 11 72 10 [2,1,7,0,4,0,6,0,5,0] [9] [] t93725 = true := by
  decide +kernel
def t56912 : CertTree := (.branch false t93799 [(2,t93800),(5,t93801),(6,t93802)])
theorem t56912_ok : checkTreeNode 11 72 9 [2,1,0,6,4,0,0,8,7,5] [] [] t56912 = true := by
  dsimp only [t56912, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t93799_ok,t93800_ok,t93801_ok,t93802_ok]
  decide +kernel
def t56911 : CertTree := (.branch false t93795 [(2,t93796),(5,t93797),(7,t93798)])
theorem t56911_ok : checkTreeNode 11 72 9 [2,1,0,6,4,0,8,0,7,5] [] [] t56911 = true := by
  dsimp only [t56911, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t93795_ok,t93796_ok,t93797_ok,t93798_ok]
  decide +kernel
def t56910 : CertTree := (.conflictDup 4 6 8 10)
theorem t56910_ok : checkTreeNode 11 72 9 [2,1,0,6,4,8,0,0,7,5] [] [] t56910 = true := by
  decide +kernel
def t56909 : CertTree := (.dual 30 [(1,p 0xaaaa9062873103186),(2,p 0x5554473143188),(2,p 0x2a79e318a),(1,p 0x1e318c)] [])
theorem t56909_ok : checkTreeNode 11 72 9 [2,1,8,6,4,0,0,0,7,5] [] [] t56909 = true := by
  decide +kernel
def t56908 : CertTree := (.dual 30 [(1,p 0x555548314398834518828c2),(2,p 0x55544731431882c418820c2),(2,p 0x2a79e318a1c318818c2),(1,p 0x1e318c)] [])
theorem t56908_ok : checkTreeNode 11 72 9 [2,1,0,6,4,0,0,0,7,5] [8] [] t56908 = true := by
  decide +kernel
def t56907 : CertTree := (.branch false t93791 [(2,t93792),(5,t93793),(6,t93794)])
theorem t56907_ok : checkTreeNode 11 72 9 [2,1,0,6,4,0,0,7,8,5] [] [] t56907 = true := by
  dsimp only [t56907, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t93791_ok,t93792_ok,t93793_ok,t93794_ok]
  decide +kernel
def t56906 : CertTree := (.branch false t93787 [(2,t93788),(5,t93789),(8,t93790)])
theorem t56906_ok : checkTreeNode 11 72 9 [2,1,0,6,4,0,8,7,0,5] [] [] t56906 = true := by
  dsimp only [t56906, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t93787_ok,t93788_ok,t93789_ok,t93790_ok]
  decide +kernel
def t56905 : CertTree := (.branch false t93783 [(2,t93784),(6,t93785),(8,t93786)])
theorem t56905_ok : checkTreeNode 11 72 9 [2,1,0,6,4,8,0,7,0,5] [] [] t56905 = true := by
  dsimp only [t56905, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t93783_ok,t93784_ok,t93785_ok,t93786_ok]
  decide +kernel
def t56904 : CertTree := (.dual 30 [(1,p 0x1529282aa9062873103186),(2,p 0xa9494154473143188),(2,p 0x54a4a079e318a),(1,p 0x29291e318c)] [])
theorem t56904_ok : checkTreeNode 11 72 9 [2,1,8,6,4,0,0,7,0,5] [] [] t56904 = true := by
  decide +kernel
def t56903 : CertTree := (.dual 30 [(1,p 0xa949415548314398834518828c2),(2,p 0xa94941544731431882c418820c2),(2,p 0x54a4a079e318a1c318818c2),(1,p 0x29291e318c)] [])
theorem t56903_ok : checkTreeNode 11 72 9 [2,1,0,6,4,0,0,7,0,5] [8] [] t56903 = true := by
  decide +kernel
def t56902 : CertTree := (.branch false t93779 [(2,t93780),(5,t93781),(7,t93782)])
theorem t56902_ok : checkTreeNode 11 72 9 [2,1,0,6,4,0,7,0,8,5] [] [] t56902 = true := by
  dsimp only [t56902, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t93779_ok,t93780_ok,t93781_ok,t93782_ok]
  decide +kernel
def t56901 : CertTree := (.branch false t93775 [(2,t93776),(5,t93777),(8,t93778)])
theorem t56901_ok : checkTreeNode 11 72 9 [2,1,0,6,4,0,7,8,0,5] [] [] t56901 = true := by
  dsimp only [t56901, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t93775_ok,t93776_ok,t93777_ok,t93778_ok]
  decide +kernel
def t56900 : CertTree := (.branch false t93771 [(2,t93772),(7,t93773),(8,t93774)])
theorem t56900_ok : checkTreeNode 11 72 9 [2,1,0,6,4,8,7,0,0,5] [] [] t56900 = true := by
  dsimp only [t56900, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t93771_ok,t93772_ok,t93773_ok,t93774_ok]
  decide +kernel
def t56899 : CertTree := (.dual 30 [(1,p 0x1554a41ca9062873103186),(2,p 0xaaa520e4473143188),(2,p 0x1529081e318a),(1,p 0xa4a4318c)] [])
theorem t56899_ok : checkTreeNode 11 72 9 [2,1,8,6,4,0,7,0,0,5] [] [] t56899 = true := by
  decide +kernel
def t56898 : CertTree := (.dual 30 [(1,p 0xaaa520e548314398834518828c2),(2,p 0xaaa520e44731431882c418820c2),(2,p 0x1529081e318a1c318818c2),(1,p 0xa4a4318c)] [])
theorem t56898_ok : checkTreeNode 11 72 9 [2,1,0,6,4,0,7,0,0,5] [8] [] t56898 = true := by
  decide +kernel
def t56897 : CertTree := (.branch false t93767 [(2,t93768),(6,t93769),(7,t93770)])
theorem t56897_ok : checkTreeNode 11 72 9 [2,1,0,6,4,7,0,0,8,5] [] [] t56897 = true := by
  dsimp only [t56897, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t93767_ok,t93768_ok,t93769_ok,t93770_ok]
  decide +kernel
def t56896 : CertTree := (.branch false t93763 [(2,t93764),(6,t93765),(8,t93766)])
theorem t56896_ok : checkTreeNode 11 72 9 [2,1,0,6,4,7,0,8,0,5] [] [] t56896 = true := by
  dsimp only [t56896, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t93763_ok,t93764_ok,t93765_ok,t93766_ok]
  decide +kernel
def t56895 : CertTree := (.branch false t93759 [(2,t93760),(7,t93761),(8,t93762)])
theorem t56895_ok : checkTreeNode 11 72 9 [2,1,0,6,4,7,8,0,0,5] [] [] t56895 = true := by
  dsimp only [t56895, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t93759_ok,t93760_ok,t93761_ok,t93762_ok]
  decide +kernel
def t56894 : CertTree := (.conflictDup 0 3 4 6)
theorem t56894_ok : checkTreeNode 11 72 9 [2,1,8,6,4,7,0,0,0,5] [] [] t56894 = true := by
  decide +kernel
def t56893 : CertTree := (.dual 30 [(1,p 0xaaaa94730839439c834518828c2),(2,p 0x55554839839ca2c418820c2),(2,p 0x2aa9e39cc1c318818c2),(1,p 0xa4a439ce)] [])
theorem t56893_ok : checkTreeNode 11 72 9 [2,1,0,6,4,7,0,0,0,5] [8] [] t56893 = true := by
  decide +kernel
def t56892 : CertTree := (.branch false t93755 [(2,t93756),(3,t93757),(5,t93758)])
theorem t56892_ok : checkTreeNode 11 72 9 [2,1,0,0,4,0,8,7,5,6] [] [] t56892 = true := by
  dsimp only [t56892, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t93755_ok,t93756_ok,t93757_ok,t93758_ok]
  decide +kernel
def t56891 : CertTree := (.conflictDup 4 6 7 9)
theorem t56891_ok : checkTreeNode 11 72 9 [2,1,0,0,4,8,0,7,5,6] [] [] t56891 = true := by
  decide +kernel
def t56890 : CertTree := (.conflictDup 3 5 7 9)
theorem t56890_ok : checkTreeNode 11 72 9 [2,1,0,8,4,0,0,7,5,6] [] [] t56890 = true := by
  decide +kernel
def t56889 : CertTree := (.conflictDup 0 3 8 10)
theorem t56889_ok : checkTreeNode 11 72 9 [2,1,8,0,4,0,0,7,5,6] [] [] t56889 = true := by
  decide +kernel
def t56888 : CertTree := (.dual 30 [(1,p 0x2aa90628f34518828c2),(2,p 0x2a88e628d2c418820c2),(2,p 0x1e78c628b1c318818c2),(1,p 0x3c63182108)] [])
theorem t56888_ok : checkTreeNode 11 72 9 [2,1,0,0,4,0,0,7,5,6] [8] [] t56888 = true := by
  decide +kernel
def t56887 : CertTree := (.branch false t93751 [(2,t93752),(3,t93753),(5,t93754)])
theorem t56887_ok : checkTreeNode 11 72 9 [2,1,0,0,4,0,7,8,5,6] [] [] t56887 = true := by
  dsimp only [t56887, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t93751_ok,t93752_ok,t93753_ok,t93754_ok]
  decide +kernel
def t56886 : CertTree := (.branch false t93747 [(2,t93748),(3,t93749),(7,t93750)])
theorem t56886_ok : checkTreeNode 11 72 9 [2,1,0,0,4,8,7,0,5,6] [] [] t56886 = true := by
  dsimp only [t56886, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t93747_ok,t93748_ok,t93749_ok,t93750_ok]
  decide +kernel
def t56885 : CertTree := (.branch false t93743 [(2,t93744),(5,t93745),(7,t93746)])
theorem t56885_ok : checkTreeNode 11 72 9 [2,1,0,8,4,0,7,0,5,6] [] [] t56885 = true := by
  dsimp only [t56885, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t93743_ok,t93744_ok,t93745_ok,t93746_ok]
  decide +kernel
def t56884 : CertTree := (.conflictDup 0 3 8 10)
theorem t56884_ok : checkTreeNode 11 72 9 [2,1,8,0,4,0,7,0,5,6] [] [] t56884 = true := by
  decide +kernel
def t56883 : CertTree := (.dual 30 [(1,p 0x54a41ca90628f34518828c2),(2,p 0x54a41c88e628d2c418820c2),(2,p 0xa42078c628b1c318818c2),(1,p 0x63182108)] [])
theorem t56883_ok : checkTreeNode 11 72 9 [2,1,0,0,4,0,7,0,5,6] [8] [] t56883 = true := by
  decide +kernel
def t56882 : CertTree := (.branch false t93739 [(2,t93740),(3,t93741),(5,t93742)])
theorem t56882_ok : checkTreeNode 11 72 9 [2,1,0,0,4,0,8,6,5,7] [] [] t56882 = true := by
  dsimp only [t56882, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t93739_ok,t93740_ok,t93741_ok,t93742_ok]
  decide +kernel
def t56881 : CertTree := (.conflictDup 4 6 8 10)
theorem t56881_ok : checkTreeNode 11 72 9 [2,1,0,0,4,8,0,6,5,7] [] [] t56881 = true := by
  decide +kernel
def t56880 : CertTree := (.conflictDup 3 5 8 10)
theorem t56880_ok : checkTreeNode 11 72 9 [2,1,0,8,4,0,0,6,5,7] [] [] t56880 = true := by
  decide +kernel
def t56879 : CertTree := (.conflictDup 0 3 7 9)
theorem t56879_ok : checkTreeNode 11 72 9 [2,1,8,0,4,0,0,6,5,7] [] [] t56879 = true := by
  decide +kernel
def t56878 : CertTree := (.dual 30 [(1,p 0x2aa90628f34518828c2),(2,p 0x2a88e628d2c418820c2),(2,p 0x1e78c628b1c318818c2),(1,p 0x3c63182108)] [])
theorem t56878_ok : checkTreeNode 11 72 9 [2,1,0,0,4,0,0,6,5,7] [8] [] t56878 = true := by
  decide +kernel
def t56877 : CertTree := (.conflictDup 6 8 8 10)
theorem t56877_ok : checkTreeNode 11 72 9 [2,1,0,0,4,0,7,6,5,8] [] [] t56877 = true := by
  decide +kernel
def t56876 : CertTree := (.dual 30 [(1,p 0x54a5245290294714a30f34518828c2),(2,p 0x2a5292294814a38d2c418820c2),(2,p 0x15294914a40b1c318818c2),(1,p 0x54a5242108),(9,p 0x5294)] [])
theorem t56876_ok : checkTreeNode 11 72 9 [2,1,0,0,4,8,7,6,5,0] [] [] t56876 = true := by
  decide +kernel
def t56875 : CertTree := (.dual 9 [(1,p 0xa94a48a520528e4c831439882c518828c2)] [])
theorem t56875_ok : checkTreeNode 11 72 9 [2,1,0,8,4,0,7,6,5,0] [] [] t56875 = true := by
  decide +kernel
def t56874 : CertTree := (.conflictDup 0 3 7 9)
theorem t56874_ok : checkTreeNode 11 72 9 [2,1,8,0,4,0,7,6,5,0] [] [] t56874 = true := by
  decide +kernel
def t56873 : CertTree := (.dual 30 [(1,p 0x15294914a40a51ca90628f34518828c2),(2,p 0x15294914a40a51c88e628d2c418820c2),(2,p 0xa94a48a52078c628b1c318818c2),(1,p 0xa94a4863182108),(9,p 0x5294)] [])
theorem t56873_ok : checkTreeNode 11 72 9 [2,1,0,0,4,0,7,6,5,0] [8] [] t56873 = true := by
  decide +kernel
def t56872 : CertTree := (.branch false t93735 [(2,t93736),(3,t93737),(5,t93738)])
theorem t56872_ok : checkTreeNode 11 72 9 [2,1,0,0,4,0,6,8,5,7] [] [] t56872 = true := by
  dsimp only [t56872, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t93735_ok,t93736_ok,t93737_ok,t93738_ok]
  decide +kernel
def t56871 : CertTree := (.conflictDup 4 6 8 10)
theorem t56871_ok : checkTreeNode 11 72 9 [2,1,0,0,4,8,6,0,5,7] [] [] t56871 = true := by
  decide +kernel
def t56870 : CertTree := (.conflictDup 3 5 8 10)
theorem t56870_ok : checkTreeNode 11 72 9 [2,1,0,8,4,0,6,0,5,7] [] [] t56870 = true := by
  decide +kernel
def t56869 : CertTree := (.advance 1 3 t93734)
theorem t56869_ok : checkTreeNode 11 72 9 [2,1,8,0,4,0,6,0,5,7] [] [] t56869 = true := by
  dsimp only [t56869, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t93734_ok]
  decide +kernel
def t56868 : CertTree := (.dual 30 [(1,p 0x54a41ca90628f34518828c2),(2,p 0x54a41c88e628d2c418820c2),(2,p 0xa42078c628b1c318818c2),(1,p 0x63182108)] [])
theorem t56868_ok : checkTreeNode 11 72 9 [2,1,0,0,4,0,6,0,5,7] [8] [] t56868 = true := by
  decide +kernel
def t56867 : CertTree := (.conflictDup 6 8 8 10)
theorem t56867_ok : checkTreeNode 11 72 9 [2,1,0,0,4,0,6,7,5,8] [] [] t56867 = true := by
  decide +kernel
def t56866 : CertTree := (.conflictDup 4 6 7 9)
theorem t56866_ok : checkTreeNode 11 72 9 [2,1,0,0,4,8,6,7,5,0] [] [] t56866 = true := by
  decide +kernel
def t56865 : CertTree := (.conflictDup 3 5 7 9)
theorem t56865_ok : checkTreeNode 11 72 9 [2,1,0,8,4,0,6,7,5,0] [] [] t56865 = true := by
  decide +kernel
def t56864 : CertTree := (.dual 11 [(1,p 0xa94a48a520528e44731468a41842082102),(1,p 0x54a52452903c63142908),(2,p 0xa94a4863182108)] [])
theorem t56864_ok : checkTreeNode 11 72 9 [2,1,8,0,4,0,6,7,5,0] [] [] t56864 = true := by
  decide +kernel
def t56863 : CertTree := (.dual 30 [(1,p 0x15294914a40a51ca90628f34518828c2),(2,p 0x15294914a40a51c88e628d2c418820c2),(2,p 0xa94a48a52078c628b1c318818c2),(1,p 0xa94a4863182108),(9,p 0x5294)] [])
theorem t56863_ok : checkTreeNode 11 72 9 [2,1,0,0,4,0,6,7,5,0] [8] [] t56863 = true := by
  decide +kernel
def t56862 : CertTree := (.conflictDup 5 7 8 10)
theorem t56862_ok : checkTreeNode 11 72 9 [2,1,0,0,4,7,6,0,5,8] [] [] t56862 = true := by
  decide +kernel
def t56861 : CertTree := (.conflictDup 5 7 7 9)
theorem t56861_ok : checkTreeNode 11 72 9 [2,1,0,0,4,7,6,8,5,0] [] [] t56861 = true := by
  decide +kernel
def t56860 : CertTree := (.dual 9997 [(625,p 0xa94a49529071483094144a0834618830c2),(208,p 0x54a524a948389418420a34618830c2)] [])
theorem t56860_ok : checkTreeNode 11 72 9 [2,1,0,8,4,7,6,0,5,0] [] [] t56860 = true := by
  decide +kernel
def t56859 : CertTree := (.conflictDup 0 3 4 6)
theorem t56859_ok : checkTreeNode 11 72 9 [2,1,8,0,4,7,6,0,5,0] [] [] t56859 = true := by
  decide +kernel
def t56858 : CertTree := (.dual 30 [(1,p 0x1529492a520e290610828f34518828c2),(2,p 0xa94a495290710830d2c418820c2),(2,p 0x15294914840b1c318818c2),(1,p 0x54a5242108),(9,p 0x5294)] [])
theorem t56858_ok : checkTreeNode 11 72 9 [2,1,0,0,4,7,6,0,5,0] [8] [] t56858 = true := by
  decide +kernel
def t56857 : CertTree := (.branch false t93730 [(2,t93731),(5,t93732),(7,t93733)])
theorem t56857_ok : checkTreeNode 11 72 9 [2,1,0,7,4,0,6,0,5,8] [] [] t56857 = true := by
  dsimp only [t56857, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t93730_ok,t93731_ok,t93732_ok,t93733_ok]
  decide +kernel
def t56856 : CertTree := (.dual 9 [(1,p 0xa94a48a520528e4c831439882c518828c2)] [])
theorem t56856_ok : checkTreeNode 11 72 9 [2,1,0,7,4,0,6,8,5,0] [] [] t56856 = true := by
  decide +kernel
def t56855 : CertTree := (.dual 9997 [(625,p 0xa94a49529071483094144a0834618830c2),(208,p 0x54a524a948389418420a34618830c2)] [])
theorem t56855_ok : checkTreeNode 11 72 9 [2,1,0,7,4,8,6,0,5,0] [] [] t56855 = true := by
  decide +kernel
def t56854 : CertTree := (.conflictDup 0 3 3 5)
theorem t56854_ok : checkTreeNode 11 72 9 [2,1,8,7,4,0,6,0,5,0] [] [] t56854 = true := by
  decide +kernel
def t56853 : CertTree := (.dual 30 [(1,p 0x1529492a520e548314398834518828c2),(2,p 0x1529492a520e44731431882c418820c2),(2,p 0x2a529229081e318a1c318818c2),(1,p 0x54a524318c),(9,p 0x5294)] [])
theorem t56853_ok : checkTreeNode 11 72 9 [2,1,0,7,4,0,6,0,5,0] [8] [] t56853 = true := by
  decide +kernel
def t56852 : CertTree := (.branch false t93725 [(3,t93726),(5,t93727),(7,t93728),(9,t93729)])
theorem t56852_ok : checkTreeNode 11 72 9 [2,1,7,0,4,0,6,0,5,0] [] [] t56852 = true := by
  dsimp only [t56852, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t93725_ok,t93726_ok,t93727_ok,t93728_ok,t93729_ok]
  decide +kernel
def t29255 : CertTree := (.branch false t56908 [(2,t56909),(5,t56910),(6,t56911),(7,t56912)])
theorem t29255_ok : checkTreeNode 11 72 8 [2,1,0,6,4,0,0,0,7,5] [] [] t29255 = true := by
  dsimp only [t29255, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t56908_ok,t56909_ok,t56910_ok,t56911_ok,t56912_ok]
  decide +kernel
def t29254 : CertTree := (.branch false t56903 [(2,t56904),(5,t56905),(6,t56906),(8,t56907)])
theorem t29254_ok : checkTreeNode 11 72 8 [2,1,0,6,4,0,0,7,0,5] [] [] t29254 = true := by
  dsimp only [t29254, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t56903_ok,t56904_ok,t56905_ok,t56906_ok,t56907_ok]
  decide +kernel
def t29253 : CertTree := (.branch false t56898 [(2,t56899),(5,t56900),(7,t56901),(8,t56902)])
theorem t29253_ok : checkTreeNode 11 72 8 [2,1,0,6,4,0,7,0,0,5] [] [] t29253 = true := by
  dsimp only [t29253, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t56898_ok,t56899_ok,t56900_ok,t56901_ok,t56902_ok]
  decide +kernel
def t29252 : CertTree := (.branch false t56893 [(2,t56894),(6,t56895),(7,t56896),(8,t56897)])
theorem t29252_ok : checkTreeNode 11 72 8 [2,1,0,6,4,7,0,0,0,5] [] [] t29252 = true := by
  dsimp only [t29252, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t56893_ok,t56894_ok,t56895_ok,t56896_ok,t56897_ok]
  decide +kernel
def t29251 : CertTree := (.conflictDup 0 3 3 5)
theorem t29251_ok : checkTreeNode 11 72 8 [2,1,7,6,4,0,0,0,0,5] [] [] t29251 = true := by
  decide +kernel
def t29250 : CertTree := (.dual 30 [(1,p 0x15555548314398834518828c2),(2,p 0x1555544731431882c418820c2),(2,p 0xaaa79e318a1c318818c2),(1,p 0x29291e318c)] [])
theorem t29250_ok : checkTreeNode 11 72 8 [2,1,0,6,4,0,0,0,0,5] [7] [] t29250 = true := by
  decide +kernel
def t29249 : CertTree := (.branch false t56888 [(2,t56889),(3,t56890),(5,t56891),(6,t56892)])
theorem t29249_ok : checkTreeNode 11 72 8 [2,1,0,0,4,0,0,7,5,6] [] [] t29249 = true := by
  dsimp only [t29249, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t56888_ok,t56889_ok,t56890_ok,t56891_ok,t56892_ok]
  decide +kernel
def t29248 : CertTree := (.branch false t56883 [(2,t56884),(3,t56885),(5,t56886),(7,t56887)])
theorem t29248_ok : checkTreeNode 11 72 8 [2,1,0,0,4,0,7,0,5,6] [] [] t29248 = true := by
  dsimp only [t29248, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t56883_ok,t56884_ok,t56885_ok,t56886_ok,t56887_ok]
  decide +kernel
def t29247 : CertTree := (.conflictDup 4 6 8 10)
theorem t29247_ok : checkTreeNode 11 72 8 [2,1,0,0,4,7,0,0,5,6] [] [] t29247 = true := by
  decide +kernel
def t29246 : CertTree := (.conflictDup 3 5 8 10)
theorem t29246_ok : checkTreeNode 11 72 8 [2,1,0,7,4,0,0,0,5,6] [] [] t29246 = true := by
  decide +kernel
def t29245 : CertTree := (.dual 1 [(1,p 0x113c63182108)] [])
theorem t29245_ok : checkTreeNode 11 72 8 [2,1,7,0,4,0,0,0,5,6] [] [] t29245 = true := by
  decide +kernel
def t29244 : CertTree := (.dual 30 [(1,p 0xaaaa90628f34518828c2),(2,p 0xaaa88e628d2c418820c2),(2,p 0xa9e78c628b1c318818c2),(1,p 0x3c63182108)] [])
theorem t29244_ok : checkTreeNode 11 72 8 [2,1,0,0,4,0,0,0,5,6] [7] [] t29244 = true := by
  decide +kernel
def t29243 : CertTree := (.branch false t56878 [(2,t56879),(3,t56880),(5,t56881),(6,t56882)])
theorem t29243_ok : checkTreeNode 11 72 8 [2,1,0,0,4,0,0,6,5,7] [] [] t29243 = true := by
  dsimp only [t29243, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t56878_ok,t56879_ok,t56880_ok,t56881_ok,t56882_ok]
  decide +kernel
def t29242 : CertTree := (.branch false t56873 [(2,t56874),(3,t56875),(5,t56876),(9,t56877)])
theorem t29242_ok : checkTreeNode 11 72 8 [2,1,0,0,4,0,7,6,5,0] [] [] t29242 = true := by
  dsimp only [t29242, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t56873_ok,t56874_ok,t56875_ok,t56876_ok,t56877_ok]
  decide +kernel
def t29241 : CertTree := (.conflictDup 4 6 7 9)
theorem t29241_ok : checkTreeNode 11 72 8 [2,1,0,0,4,7,0,6,5,0] [] [] t29241 = true := by
  decide +kernel
def t29240 : CertTree := (.conflictDup 3 5 7 9)
theorem t29240_ok : checkTreeNode 11 72 8 [2,1,0,7,4,0,0,6,5,0] [] [] t29240 = true := by
  decide +kernel
def t29239 : CertTree := (.dual 16 [(1,p 0x15294914a4134c831468a41852082902),(1,p 0xa94a48f3463142108),(5,p 0x2a52923c63182108),(1,p 0x52943c63182108)] [])
theorem t29239_ok : checkTreeNode 11 72 8 [2,1,7,0,4,0,0,6,5,0] [] [] t29239 = true := by
  decide +kernel
def t29238 : CertTree := (.dual 30 [(1,p 0x2a529229482aa90628f34518828c2),(2,p 0x2a529229482a88e628d2c418820c2),(2,p 0x2a529229481e78c628b1c318818c2),(1,p 0x2a52923c63182108),(9,p 0x5294)] [])
theorem t29238_ok : checkTreeNode 11 72 8 [2,1,0,0,4,0,0,6,5,0] [7] [] t29238 = true := by
  decide +kernel
def t29237 : CertTree := (.branch false t56868 [(2,t56869),(3,t56870),(5,t56871),(7,t56872)])
theorem t29237_ok : checkTreeNode 11 72 8 [2,1,0,0,4,0,6,0,5,7] [] [] t29237 = true := by
  dsimp only [t29237, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t56868_ok,t56869_ok,t56870_ok,t56871_ok,t56872_ok]
  decide +kernel
def t29236 : CertTree := (.branch false t56863 [(2,t56864),(3,t56865),(5,t56866),(9,t56867)])
theorem t29236_ok : checkTreeNode 11 72 8 [2,1,0,0,4,0,6,7,5,0] [] [] t29236 = true := by
  dsimp only [t29236, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t56863_ok,t56864_ok,t56865_ok,t56866_ok,t56867_ok]
  decide +kernel
def t29235 : CertTree := (.branch false t56858 [(2,t56859),(3,t56860),(7,t56861),(9,t56862)])
theorem t29235_ok : checkTreeNode 11 72 8 [2,1,0,0,4,7,6,0,5,0] [] [] t29235 = true := by
  dsimp only [t29235, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t56858_ok,t56859_ok,t56860_ok,t56861_ok,t56862_ok]
  decide +kernel
def t29234 : CertTree := (.branch false t56853 [(2,t56854),(5,t56855),(7,t56856),(9,t56857)])
theorem t29234_ok : checkTreeNode 11 72 8 [2,1,0,7,4,0,6,0,5,0] [] [] t29234 = true := by
  dsimp only [t29234, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t56853_ok,t56854_ok,t56855_ok,t56856_ok,t56857_ok]
  decide +kernel
def t29233 : CertTree := (.advance 1 3 t56852)
theorem t29233_ok : checkTreeNode 11 72 8 [2,1,7,0,4,0,6,0,5,0] [] [] t29233 = true := by
  dsimp only [t29233, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t56852_ok]
  decide +kernel
def t29232 : CertTree := (.dual 30 [(1,p 0x2a529254a41ca90628f34518828c2),(2,p 0x2a529254a41c88e628d2c418820c2),(2,p 0xa94a48a42078c628b1c318818c2),(1,p 0xa94a4863182108),(9,p 0x5294)] [])
theorem t29232_ok : checkTreeNode 11 72 8 [2,1,0,0,4,0,6,0,5,0] [7] [] t29232 = true := by
  decide +kernel
def t12167 : CertTree := (.branch false t29250 [(2,t29251),(5,t29252),(6,t29253),(7,t29254),(8,t29255)])
theorem t12167_ok : checkTreeNode 11 72 7 [2,1,0,6,4,0,0,0,0,5] [] [] t12167 = true := by
  dsimp only [t12167, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t29250_ok,t29251_ok,t29252_ok,t29253_ok,t29254_ok,t29255_ok]
  decide +kernel
def t12166 : CertTree := (.dual 10 [(1,p 0x1555344731468a41852082902),(1,p 0x1544f3463142108),(2,p 0x2689e318c),(1,p 0x9a239ce)] [])
theorem t12166_ok : checkTreeNode 11 72 7 [2,1,6,0,4,0,0,0,0,5] [] [] t12166 = true := by
  decide +kernel
def t12165 : CertTree := (.dual 30 [(1,p 0x2aaaaa90628f34518828c2),(2,p 0x2aaaa88e628d2c418820c2),(2,p 0x2aa9e78c628b1c318818c2),(1,p 0x52523c63182108)] [])
theorem t12165_ok : checkTreeNode 11 72 7 [2,1,0,0,4,0,0,0,0,5] [6] [] t12165 = true := by
  decide +kernel
def t12164 : CertTree := (.branch false t29244 [(2,t29245),(3,t29246),(5,t29247),(6,t29248),(7,t29249)])
theorem t12164_ok : checkTreeNode 11 72 7 [2,1,0,0,4,0,0,0,5,6] [] [] t12164 = true := by
  dsimp only [t12164, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t29244_ok,t29245_ok,t29246_ok,t29247_ok,t29248_ok,t29249_ok]
  decide +kernel
def t12163 : CertTree := (.branch false t29238 [(2,t29239),(3,t29240),(5,t29241),(6,t29242),(9,t29243)])
theorem t12163_ok : checkTreeNode 11 72 7 [2,1,0,0,4,0,0,6,5,0] [] [] t12163 = true := by
  dsimp only [t12163, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t29238_ok,t29239_ok,t29240_ok,t29241_ok,t29242_ok,t29243_ok]
  decide +kernel
def t12162 : CertTree := (.branch false t29232 [(2,t29233),(3,t29234),(5,t29235),(7,t29236),(9,t29237)])
theorem t12162_ok : checkTreeNode 11 72 7 [2,1,0,0,4,0,6,0,5,0] [] [] t12162 = true := by
  dsimp only [t12162, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t29232_ok,t29233_ok,t29234_ok,t29235_ok,t29236_ok,t29237_ok]
  decide +kernel
end Pure11L72
