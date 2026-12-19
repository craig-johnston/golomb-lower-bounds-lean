import Pure11L72C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000

namespace Pure11L72
open LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge
open LeapsInBounds.Golomb
def t228729 : CertTree := (.conflictDup 1 4 6 10)
theorem t228729_ok : checkTreeNode 11 72 17 [1,5,16,9,8,2,12,11,4,3] [13] [] t228729 = true := by
  decide +kernel
def t228728 : CertTree := (.dual 30 [(1,p 0x34518828c2),(2,p 0x2c418820c2),(2,p 0x1c318818c2)] [])
theorem t228728_ok : checkTreeNode 11 72 17 [1,5,0,9,8,2,12,11,4,3] [16,13] [] t228728 = true := by
  decide +kernel
def t228727 : CertTree := (.conflictDup 5 7 7 10)
theorem t228727_ok : checkTreeNode 11 72 17 [1,5,8,9,10,2,16,11,4,3] [] [] t228727 = true := by
  decide +kernel
def t228726 : CertTree := (.dual 2 [(2,p 0x39ce)] [])
theorem t228726_ok : checkTreeNode 11 72 17 [1,5,8,9,10,2,0,11,4,3] [16] [] t228726 = true := by
  decide +kernel
def t226270 : CertTree := (.conflictDup 4 7 7 10)
theorem t226270_ok : checkTreeNode 11 72 16 [1,5,11,9,12,2,8,15,4,3] [13] [] t226270 = true := by
  decide +kernel
def t226269 : CertTree := (.dual 30 [(1,p 0xa94838a418420a),(2,p 0x54a41c420c),(2,p 0x5210)] [])
theorem t226269_ok : checkTreeNode 11 72 16 [1,5,11,9,12,2,8,0,4,3] [15,13] [] t226269 = true := by
  decide +kernel
def t226268 : CertTree := (.branch false t228728 [(2,t228729)])
theorem t226268_ok : checkTreeNode 11 72 16 [1,5,0,9,8,2,12,11,4,3] [13] [] t226268 = true := by
  dsimp only [t226268, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t228728_ok,t228729_ok]
  decide +kernel
def t226267 : CertTree := (.branch false t228726 [(6,t228727)])
theorem t226267_ok : checkTreeNode 11 72 16 [1,5,8,9,10,2,0,11,4,3] [] [] t226267 = true := by
  dsimp only [t226267, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t228726_ok,t228727_ok]
  decide +kernel
def t221353 : CertTree := (.conflictDup 0 3 7 9)
theorem t221353_ok : checkTreeNode 11 72 15 [1,5,12,13,9,2,8,14,4,3] [] [] t221353 = true := by
  decide +kernel
def t221352 : CertTree := (.dual 1 [] [])
theorem t221352_ok : checkTreeNode 11 72 15 [1,5,12,13,9,2,8,0,4,3] [14] [] t221352 = true := by
  decide +kernel
def t221351 : CertTree := (.branch false t226269 [(7,t226270)])
theorem t221351_ok : checkTreeNode 11 72 15 [1,5,11,9,12,2,8,0,4,3] [13] [] t221351 = true := by
  dsimp only [t221351, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t226269_ok,t226270_ok]
  decide +kernel
def t221350 : CertTree := (.conflictDup 0 4 6 9)
theorem t221350_ok : checkTreeNode 11 72 15 [1,5,11,9,13,2,8,14,4,3] [12] [] t221350 = true := by
  decide +kernel
def t221349 : CertTree := (.dual 30 [(1,p 0xa94838a418420a),(2,p 0x54a41c420c),(2,p 0x5210)] [])
theorem t221349_ok : checkTreeNode 11 72 15 [1,5,11,9,13,2,8,0,4,3] [14,12] [] t221349 = true := by
  decide +kernel
def t221348 : CertTree := (.conflictDup 2 4 7 10)
theorem t221348_ok : checkTreeNode 11 72 15 [1,5,12,9,13,2,8,14,4,3] [11] [] t221348 = true := by
  decide +kernel
def t221347 : CertTree := (.dual 30 [(1,p 0xa94838a418420a),(2,p 0x54a41c420c),(2,p 0x5210)] [])
theorem t221347_ok : checkTreeNode 11 72 15 [1,5,12,9,13,2,8,0,4,3] [14,11] [] t221347 = true := by
  decide +kernel
def t221346 : CertTree := (.conflictDup 5 7 7 10)
theorem t221346_ok : checkTreeNode 11 72 15 [1,5,12,11,8,2,14,9,4,3] [] [] t221346 = true := by
  decide +kernel
def t221345 : CertTree := (.dual 2 [(1,p 0x1e39cc)] [])
theorem t221345_ok : checkTreeNode 11 72 15 [1,5,12,11,8,2,0,9,4,3] [14] [] t221345 = true := by
  decide +kernel
def t221344 : CertTree := (.conflictDup 3 5 7 10)
theorem t221344_ok : checkTreeNode 11 72 15 [1,5,12,13,8,2,9,14,4,3] [] [] t221344 = true := by
  decide +kernel
def t221343 : CertTree := (.dual 1 [] [])
theorem t221343_ok : checkTreeNode 11 72 15 [1,5,12,13,8,2,9,0,4,3] [14] [] t221343 = true := by
  decide +kernel
def t221342 : CertTree := (.advance 7 9 t226268)
theorem t221342_ok : checkTreeNode 11 72 15 [1,5,0,9,8,2,12,11,4,3] [13] [] t221342 = true := by
  dsimp only [t221342, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t226268_ok]
  decide +kernel
def t221341 : CertTree := (.conflictDup 4 7 7 10)
theorem t221341_ok : checkTreeNode 11 72 15 [1,5,0,8,10,2,9,14,4,3] [13] [] t221341 = true := by
  decide +kernel
def t221340 : CertTree := (.conflictDup 0 3 3 6)
theorem t221340_ok : checkTreeNode 11 72 15 [1,5,14,8,10,2,9,0,4,3] [13] [] t221340 = true := by
  decide +kernel
def t221339 : CertTree := (.dual 30 [(1,p 0xa94838a418420a34518828c2),(2,p 0x54a41c420c2c418820c2),(2,p 0x52101c318818c2)] [])
theorem t221339_ok : checkTreeNode 11 72 15 [1,5,0,8,10,2,9,0,4,3] [14,13] [] t221339 = true := by
  decide +kernel
def t221338 : CertTree := (.conflictDup 3 5 7 10)
theorem t221338_ok : checkTreeNode 11 72 15 [1,5,12,8,13,2,9,14,4,3] [10] [] t221338 = true := by
  decide +kernel
def t221337 : CertTree := (.dual 30 [(1,p 0xa94838a418420a),(2,p 0x54a41c420c),(2,p 0x5210)] [])
theorem t221337_ok : checkTreeNode 11 72 15 [1,5,12,8,13,2,9,0,4,3] [14,10] [] t221337 = true := by
  decide +kernel
def t221336 : CertTree := (.conflictDup 4 7 7 10)
theorem t221336_ok : checkTreeNode 11 72 15 [1,5,0,8,9,2,10,14,4,3] [13] [] t221336 = true := by
  decide +kernel
def t221335 : CertTree := (.conflictDup 1 3 3 6)
theorem t221335_ok : checkTreeNode 11 72 15 [1,5,14,8,9,2,10,0,4,3] [13] [] t221335 = true := by
  decide +kernel
def t221334 : CertTree := (.dual 30 [(1,p 0xa94838a418420a34518828c2),(2,p 0x54a41c420c2c418820c2),(2,p 0x52101c318818c2)] [])
theorem t221334_ok : checkTreeNode 11 72 15 [1,5,0,8,9,2,10,0,4,3] [14,13] [] t221334 = true := by
  decide +kernel
def t221333 : CertTree := (.advance 7 9 t226267)
theorem t221333_ok : checkTreeNode 11 72 15 [1,5,8,9,10,2,0,11,4,3] [] [] t221333 = true := by
  dsimp only [t221333, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t226267_ok]
  decide +kernel
def t209995 : CertTree := (.conflictDup 4 6 7 10)
theorem t209995_ok : checkTreeNode 11 72 14 [1,5,0,10,13,2,9,8,4,3] [] [] t209995 = true := by
  decide +kernel
def t209994 : CertTree := (.conflictDup 2 4 5 9)
theorem t209994_ok : checkTreeNode 11 72 14 [1,5,13,10,0,2,9,8,4,3] [] [] t209994 = true := by
  decide +kernel
def t209993 : CertTree := (.dual 30 [(1,p 0x22394834518828c2),(2,p 0x1e31482c418820c2),(2,p 0x1a29481c318818c2),(1,p 0x294a)] [])
theorem t209993_ok : checkTreeNode 11 72 14 [1,5,0,10,0,2,9,8,4,3] [13] [] t209993 = true := by
  decide +kernel
def t209992 : CertTree := (.conflictDup 5 7 7 10)
theorem t209992_ok : checkTreeNode 11 72 14 [1,5,0,10,9,2,13,8,4,3] [] [] t209992 = true := by
  decide +kernel
def t209991 : CertTree := (.conflictDup 0 3 3 5)
theorem t209991_ok : checkTreeNode 11 72 14 [1,5,13,10,9,2,0,8,4,3] [] [] t209991 = true := by
  decide +kernel
def t209990 : CertTree := (.dual 1 [(1,p 0x739c18c6)] [])
theorem t209990_ok : checkTreeNode 11 72 14 [1,5,0,10,9,2,0,8,4,3] [13] [] t209990 = true := by
  decide +kernel
def t209989 : CertTree := (.conflictDup 3 5 6 8)
theorem t209989_ok : checkTreeNode 11 72 14 [1,5,0,12,9,2,8,13,4,3] [] [] t209989 = true := by
  decide +kernel
def t209988 : CertTree := (.conflictDup 0 3 4 7)
theorem t209988_ok : checkTreeNode 11 72 14 [1,5,13,12,9,2,8,0,4,3] [] [] t209988 = true := by
  decide +kernel
def t209987 : CertTree := (.dual 1 [] [])
theorem t209987_ok : checkTreeNode 11 72 14 [1,5,0,12,9,2,8,0,4,3] [13] [] t209987 = true := by
  decide +kernel
def t209986 : CertTree := (.conflictDup 1 3 7 9)
theorem t209986_ok : checkTreeNode 11 72 14 [1,5,12,0,9,2,8,13,4,3] [] [] t209986 = true := by
  decide +kernel
def t209985 : CertTree := (.branch false t221352 [(7,t221353)])
theorem t209985_ok : checkTreeNode 11 72 14 [1,5,12,13,9,2,8,0,4,3] [] [] t209985 = true := by
  dsimp only [t209985, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t221352_ok,t221353_ok]
  decide +kernel
def t209984 : CertTree := (.dual 1 [] [])
theorem t209984_ok : checkTreeNode 11 72 14 [1,5,12,0,9,2,8,0,4,3] [13] [] t209984 = true := by
  decide +kernel
def t209983 : CertTree := (.conflictDup 2 4 7 10)
theorem t209983_ok : checkTreeNode 11 72 14 [1,5,11,9,12,2,8,13,4,3] [] [] t209983 = true := by
  decide +kernel
def t209982 : CertTree := (.advance 4 6 t221351)
theorem t209982_ok : checkTreeNode 11 72 14 [1,5,11,9,12,2,8,0,4,3] [13] [] t209982 = true := by
  dsimp only [t209982, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t221351_ok]
  decide +kernel
def t209981 : CertTree := (.conflictDup 2 4 7 10)
theorem t209981_ok : checkTreeNode 11 72 14 [1,5,11,9,0,2,8,13,4,3] [12] [] t209981 = true := by
  decide +kernel
def t209980 : CertTree := (.branch false t221349 [(7,t221350)])
theorem t209980_ok : checkTreeNode 11 72 14 [1,5,11,9,13,2,8,0,4,3] [12] [] t209980 = true := by
  dsimp only [t209980, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t221349_ok,t221350_ok]
  decide +kernel
def t209979 : CertTree := (.dual 30 [(1,p 0x1529071483111ca40c51852882942),(2,p 0x54a41c420c3c62902946),(2,p 0x29081a2948),(1,p 0x294a)] [])
theorem t209979_ok : checkTreeNode 11 72 14 [1,5,11,9,0,2,8,0,4,3] [13,12] [] t209979 = true := by
  decide +kernel
def t209978 : CertTree := (.conflictDup 1 3 7 9)
theorem t209978_ok : checkTreeNode 11 72 14 [1,5,12,9,0,2,8,13,4,3] [11] [] t209978 = true := by
  decide +kernel
def t209977 : CertTree := (.branch false t221347 [(7,t221348)])
theorem t209977_ok : checkTreeNode 11 72 14 [1,5,12,9,13,2,8,0,4,3] [11] [] t209977 = true := by
  dsimp only [t209977, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t221347_ok,t221348_ok]
  decide +kernel
def t209976 : CertTree := (.dual 30 [(1,p 0x1529071483111ca40c51852882942),(2,p 0x54a41c420c3c62902946),(2,p 0x29081a2948),(1,p 0x294a)] [])
theorem t209976_ok : checkTreeNode 11 72 14 [1,5,12,9,0,2,8,0,4,3] [13,11] [] t209976 = true := by
  decide +kernel
def t209975 : CertTree := (.branch false t221345 [(6,t221346)])
theorem t209975_ok : checkTreeNode 11 72 14 [1,5,12,11,8,2,0,9,4,3] [] [] t209975 = true := by
  dsimp only [t209975, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t221345_ok,t221346_ok]
  decide +kernel
def t209974 : CertTree := (.conflictDup 3 5 7 10)
theorem t209974_ok : checkTreeNode 11 72 14 [1,5,0,12,8,2,9,13,4,3] [] [] t209974 = true := by
  decide +kernel
def t209973 : CertTree := (.conflictDup 0 3 4 7)
theorem t209973_ok : checkTreeNode 11 72 14 [1,5,13,12,8,2,9,0,4,3] [] [] t209973 = true := by
  decide +kernel
def t209972 : CertTree := (.dual 1 [] [])
theorem t209972_ok : checkTreeNode 11 72 14 [1,5,0,12,8,2,9,0,4,3] [13] [] t209972 = true := by
  decide +kernel
def t209971 : CertTree := (.conflictDup 1 3 7 9)
theorem t209971_ok : checkTreeNode 11 72 14 [1,5,12,0,8,2,9,13,4,3] [] [] t209971 = true := by
  decide +kernel
def t209970 : CertTree := (.branch false t221343 [(7,t221344)])
theorem t209970_ok : checkTreeNode 11 72 14 [1,5,12,13,8,2,9,0,4,3] [] [] t209970 = true := by
  dsimp only [t209970, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t221343_ok,t221344_ok]
  decide +kernel
def t209969 : CertTree := (.dual 1 [] [])
theorem t209969_ok : checkTreeNode 11 72 14 [1,5,12,0,8,2,9,0,4,3] [13] [] t209969 = true := by
  decide +kernel
def t209968 : CertTree := (.conflictDup 1 3 7 10)
theorem t209968_ok : checkTreeNode 11 72 14 [1,5,13,9,8,2,12,11,4,3] [] [] t209968 = true := by
  decide +kernel
def t209967 : CertTree := (.advance 5 7 t221342)
theorem t209967_ok : checkTreeNode 11 72 14 [1,5,0,9,8,2,12,11,4,3] [13] [] t209967 = true := by
  dsimp only [t209967, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t221342_ok]
  decide +kernel
def t209966 : CertTree := (.conflictDup 5 7 7 9)
theorem t209966_ok : checkTreeNode 11 72 14 [1,5,0,9,8,2,13,11,4,3] [12] [] t209966 = true := by
  decide +kernel
def t209965 : CertTree := (.conflictDup 1 3 7 10)
theorem t209965_ok : checkTreeNode 11 72 14 [1,5,13,9,8,2,0,11,4,3] [12] [] t209965 = true := by
  decide +kernel
def t209964 : CertTree := (.dual 30 [(1,p 0xa94730839439c834518828c2),(2,p 0x54839839ca2c418820c2),(2,p 0x1e39cc1c318818c2),(1,p 0x39ce)] [])
theorem t209964_ok : checkTreeNode 11 72 14 [1,5,0,9,8,2,0,11,4,3] [13,12] [] t209964 = true := by
  decide +kernel
def t209963 : CertTree := (.conflictDup 3 6 7 10)
theorem t209963_ok : checkTreeNode 11 72 14 [1,5,0,8,10,2,9,13,4,3] [] [] t209963 = true := by
  decide +kernel
def t209962 : CertTree := (.conflictDup 2 4 4 7)
theorem t209962_ok : checkTreeNode 11 72 14 [1,5,13,8,10,2,9,0,4,3] [] [] t209962 = true := by
  decide +kernel
def t209961 : CertTree := (.branch false t221339 [(2,t221340),(7,t221341)])
theorem t209961_ok : checkTreeNode 11 72 14 [1,5,0,8,10,2,9,0,4,3] [13] [] t209961 = true := by
  dsimp only [t209961, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t221339_ok,t221340_ok,t221341_ok]
  decide +kernel
def t209960 : CertTree := (.conflictDup 0 4 5 8)
theorem t209960_ok : checkTreeNode 11 72 14 [1,5,10,8,0,2,9,13,4,3] [12] [] t209960 = true := by
  decide +kernel
def t209959 : CertTree := (.conflictDup 0 4 4 7)
theorem t209959_ok : checkTreeNode 11 72 14 [1,5,10,8,13,2,9,0,4,3] [12] [] t209959 = true := by
  decide +kernel
def t209958 : CertTree := (.dual 30 [(1,p 0x1529071483111ca40c51852882942),(2,p 0x54a41c420c3c62902946),(2,p 0x29081a2948),(1,p 0x294a)] [])
theorem t209958_ok : checkTreeNode 11 72 14 [1,5,10,8,0,2,9,0,4,3] [13,12] [] t209958 = true := by
  decide +kernel
def t209957 : CertTree := (.conflictDup 2 4 7 10)
theorem t209957_ok : checkTreeNode 11 72 14 [1,5,12,8,0,2,9,13,4,3] [10] [] t209957 = true := by
  decide +kernel
def t209956 : CertTree := (.branch false t221337 [(7,t221338)])
theorem t209956_ok : checkTreeNode 11 72 14 [1,5,12,8,13,2,9,0,4,3] [10] [] t209956 = true := by
  dsimp only [t209956, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t221337_ok,t221338_ok]
  decide +kernel
def t209955 : CertTree := (.dual 30 [(1,p 0x1529071483111ca40c51852882942),(2,p 0x54a41c420c3c62902946),(2,p 0x29081a2948),(1,p 0x294a)] [])
theorem t209955_ok : checkTreeNode 11 72 14 [1,5,12,8,0,2,9,0,4,3] [13,10] [] t209955 = true := by
  decide +kernel
def t209954 : CertTree := (.conflictDup 3 5 7 9)
theorem t209954_ok : checkTreeNode 11 72 14 [1,5,0,8,9,2,10,13,4,3] [] [] t209954 = true := by
  decide +kernel
def t209953 : CertTree := (.conflictDup 2 4 4 7)
theorem t209953_ok : checkTreeNode 11 72 14 [1,5,13,8,9,2,10,0,4,3] [] [] t209953 = true := by
  decide +kernel
def t209952 : CertTree := (.branch false t221334 [(2,t221335),(7,t221336)])
theorem t209952_ok : checkTreeNode 11 72 14 [1,5,0,8,9,2,10,0,4,3] [13] [] t209952 = true := by
  dsimp only [t209952, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t221334_ok,t221335_ok,t221336_ok]
  decide +kernel
def t209951 : CertTree := (.conflictDup 0 3 7 9)
theorem t209951_ok : checkTreeNode 11 72 14 [1,5,11,8,0,2,10,13,4,3] [9] [] t209951 = true := by
  decide +kernel
def t209950 : CertTree := (.conflictDup 0 4 4 7)
theorem t209950_ok : checkTreeNode 11 72 14 [1,5,11,8,13,2,10,0,4,3] [9] [] t209950 = true := by
  decide +kernel
def t209949 : CertTree := (.dual 30 [(1,p 0x1529071483111ca40c51852882942),(2,p 0x54a41c420c3c62902946),(2,p 0x29081a2948),(1,p 0x294a)] [])
theorem t209949_ok : checkTreeNode 11 72 14 [1,5,11,8,0,2,10,0,4,3] [13,9] [] t209949 = true := by
  decide +kernel
def t209948 : CertTree := (.advance 0 3 t221333)
theorem t209948_ok : checkTreeNode 11 72 14 [1,5,8,9,10,2,0,11,4,3] [] [] t209948 = true := by
  dsimp only [t209948, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t221333_ok]
  decide +kernel
def t187943 : CertTree := (.branch false t209993 [(2,t209994),(4,t209995)])
theorem t187943_ok : checkTreeNode 11 72 13 [1,5,0,10,0,2,9,8,4,3] [] [] t187943 = true := by
  dsimp only [t187943, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t209993_ok,t209994_ok,t209995_ok]
  decide +kernel
def t187942 : CertTree := (.branch false t209990 [(2,t209991),(6,t209992)])
theorem t187942_ok : checkTreeNode 11 72 13 [1,5,0,10,9,2,0,8,4,3] [] [] t187942 = true := by
  dsimp only [t187942, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t209990_ok,t209991_ok,t209992_ok]
  decide +kernel
def t187941 : CertTree := (.conflictDup 3 5 5 9)
theorem t187941_ok : checkTreeNode 11 72 13 [1,5,0,11,12,2,8,9,4,3] [] [] t187941 = true := by
  decide +kernel
def t187940 : CertTree := (.conflictDup 1 3 6 8)
theorem t187940_ok : checkTreeNode 11 72 13 [1,5,12,11,0,2,8,9,4,3] [] [] t187940 = true := by
  decide +kernel
def t187939 : CertTree := (.dual 30 [(1,p 0x22394834518828c2),(2,p 0x1e31482c418820c2),(2,p 0x1a29481c318818c2),(1,p 0x294a)] [])
theorem t187939_ok : checkTreeNode 11 72 13 [1,5,0,11,0,2,8,9,4,3] [12] [] t187939 = true := by
  decide +kernel
def t187938 : CertTree := (.conflictDup 4 7 7 10)
theorem t187938_ok : checkTreeNode 11 72 13 [1,5,0,0,9,2,8,12,4,3] [] [] t187938 = true := by
  decide +kernel
def t187937 : CertTree := (.branch false t209987 [(2,t209988),(7,t209989)])
theorem t187937_ok : checkTreeNode 11 72 13 [1,5,0,12,9,2,8,0,4,3] [] [] t187937 = true := by
  dsimp only [t187937, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t209987_ok,t209988_ok,t209989_ok]
  decide +kernel
def t187936 : CertTree := (.branch false t209984 [(3,t209985),(7,t209986)])
theorem t187936_ok : checkTreeNode 11 72 13 [1,5,12,0,9,2,8,0,4,3] [] [] t187936 = true := by
  dsimp only [t187936, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t209984_ok,t209985_ok,t209986_ok]
  decide +kernel
def t187935 : CertTree := (.dual 1 [(1,p 0x21081218c6)] [])
theorem t187935_ok : checkTreeNode 11 72 13 [1,5,0,0,9,2,8,0,4,3] [12] [] t187935 = true := by
  decide +kernel
def t187934 : CertTree := (.conflictDup 3 6 6 9)
theorem t187934_ok : checkTreeNode 11 72 13 [1,5,0,9,12,2,8,11,4,3] [] [] t187934 = true := by
  decide +kernel
def t187933 : CertTree := (.conflictDup 0 3 7 10)
theorem t187933_ok : checkTreeNode 11 72 13 [1,5,12,9,0,2,8,11,4,3] [] [] t187933 = true := by
  decide +kernel
def t187932 : CertTree := (.dual 10001 [(833,p 0x1e39482c418820c2),(834,p 0x1e314824418818c2)] [])
theorem t187932_ok : checkTreeNode 11 72 13 [1,5,0,9,0,2,8,11,4,3] [12] [] t187932 = true := by
  decide +kernel
def t187931 : CertTree := (.conflictDup 3 5 6 8)
theorem t187931_ok : checkTreeNode 11 72 13 [1,5,0,9,11,2,8,12,4,3] [] [] t187931 = true := by
  decide +kernel
def t187930 : CertTree := (.conflictDup 2 4 4 7)
theorem t187930_ok : checkTreeNode 11 72 13 [1,5,12,9,11,2,8,0,4,3] [] [] t187930 = true := by
  decide +kernel
def t187929 : CertTree := (.dual 1 [(1,p 0x842018c6)] [])
theorem t187929_ok : checkTreeNode 11 72 13 [1,5,0,9,11,2,8,0,4,3] [12] [] t187929 = true := by
  decide +kernel
def t187928 : CertTree := (.conflictDup 1 3 7 9)
theorem t187928_ok : checkTreeNode 11 72 13 [1,5,11,9,0,2,8,12,4,3] [] [] t187928 = true := by
  decide +kernel
def t187927 : CertTree := (.branch false t209982 [(7,t209983)])
theorem t187927_ok : checkTreeNode 11 72 13 [1,5,11,9,12,2,8,0,4,3] [] [] t187927 = true := by
  dsimp only [t187927, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t209982_ok,t209983_ok]
  decide +kernel
def t187926 : CertTree := (.branch false t209979 [(4,t209980),(7,t209981)])
theorem t187926_ok : checkTreeNode 11 72 13 [1,5,11,9,0,2,8,0,4,3] [12] [] t187926 = true := by
  dsimp only [t187926, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t209979_ok,t209980_ok,t209981_ok]
  decide +kernel
def t187925 : CertTree := (.dual 10001 [(833,p 0x1e39482c418820c2),(834,p 0x1e314824418818c2)] [])
theorem t187925_ok : checkTreeNode 11 72 13 [1,5,0,9,0,2,8,12,4,3] [11] [] t187925 = true := by
  decide +kernel
def t187924 : CertTree := (.dual 1 [(1,p 0x842018c6)] [])
theorem t187924_ok : checkTreeNode 11 72 13 [1,5,0,9,12,2,8,0,4,3] [11] [] t187924 = true := by
  decide +kernel
def t187923 : CertTree := (.branch false t209976 [(4,t209977),(7,t209978)])
theorem t187923_ok : checkTreeNode 11 72 13 [1,5,12,9,0,2,8,0,4,3] [11] [] t187923 = true := by
  dsimp only [t187923, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t209976_ok,t209977_ok,t209978_ok]
  decide +kernel
def t187922 : CertTree := (.dual 30 [(1,p 0x2a520e290622394834518828c2),(2,p 0x2a520e21061e31482c418820c2),(2,p 0x29081a29481c318818c2),(1,p 0x294a)] [])
theorem t187922_ok : checkTreeNode 11 72 13 [1,5,0,9,0,2,8,0,4,3] [12,11] [] t187922 = true := by
  decide +kernel
def t187921 : CertTree := (.dual 4 [(4,p 0x2108)] [])
theorem t187921_ok : checkTreeNode 11 72 13 [1,5,9,0,11,2,8,12,4,3] [] [] t187921 = true := by
  decide +kernel
def t187920 : CertTree := (.conflictDup 2 4 4 7)
theorem t187920_ok : checkTreeNode 11 72 13 [1,5,9,12,11,2,8,0,4,3] [] [] t187920 = true := by
  decide +kernel
def t187919 : CertTree := (.dual 2 [(2,p 0x4210)] [])
theorem t187919_ok : checkTreeNode 11 72 13 [1,5,9,0,11,2,8,0,4,3] [12] [] t187919 = true := by
  decide +kernel
def t187918 : CertTree := (.conflictDup 2 4 6 8)
theorem t187918_ok : checkTreeNode 11 72 13 [1,5,9,11,0,2,8,12,4,3] [] [] t187918 = true := by
  decide +kernel
def t187917 : CertTree := (.conflictDup 1 3 4 6)
theorem t187917_ok : checkTreeNode 11 72 13 [1,5,9,11,12,2,8,0,4,3] [] [] t187917 = true := by
  decide +kernel
def t187916 : CertTree := (.dual 2 [(1,p 0x9420314a)] [])
theorem t187916_ok : checkTreeNode 11 72 13 [1,5,9,11,0,2,8,0,4,3] [12] [] t187916 = true := by
  decide +kernel
def t187915 : CertTree := (.conflictDup 3 6 6 8)
theorem t187915_ok : checkTreeNode 11 72 13 [1,5,0,11,8,2,12,9,4,3] [] [] t187915 = true := by
  decide +kernel
def t187914 : CertTree := (.advance 7 9 t209975)
theorem t187914_ok : checkTreeNode 11 72 13 [1,5,12,11,8,2,0,9,4,3] [] [] t187914 = true := by
  dsimp only [t187914, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t209975_ok]
  decide +kernel
def t187913 : CertTree := (.dual 2 [(1,p 0xf1ce60e18c4)] [])
theorem t187913_ok : checkTreeNode 11 72 13 [1,5,0,11,8,2,0,9,4,3] [12] [] t187913 = true := by
  decide +kernel
def t187912 : CertTree := (.conflictDup 4 7 7 10)
theorem t187912_ok : checkTreeNode 11 72 13 [1,5,0,0,8,2,9,12,4,3] [] [] t187912 = true := by
  decide +kernel
def t187911 : CertTree := (.branch false t209972 [(2,t209973),(7,t209974)])
theorem t187911_ok : checkTreeNode 11 72 13 [1,5,0,12,8,2,9,0,4,3] [] [] t187911 = true := by
  dsimp only [t187911, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t209972_ok,t209973_ok,t209974_ok]
  decide +kernel
def t187910 : CertTree := (.branch false t209969 [(3,t209970),(7,t209971)])
theorem t187910_ok : checkTreeNode 11 72 13 [1,5,12,0,8,2,9,0,4,3] [] [] t187910 = true := by
  dsimp only [t187910, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t209969_ok,t209970_ok,t209971_ok]
  decide +kernel
def t187909 : CertTree := (.dual 1 [(1,p 0x21081218c6)] [])
theorem t187909_ok : checkTreeNode 11 72 13 [1,5,0,0,8,2,9,0,4,3] [12] [] t187909 = true := by
  decide +kernel
def t187908 : CertTree := (.branch false t209967 [(2,t209968)])
theorem t187908_ok : checkTreeNode 11 72 13 [1,5,0,9,8,2,12,11,4,3] [] [] t187908 = true := by
  dsimp only [t187908, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t209967_ok,t209968_ok]
  decide +kernel
def t187907 : CertTree := (.conflictDup 0 3 7 10)
theorem t187907_ok : checkTreeNode 11 72 13 [1,5,12,9,8,2,0,11,4,3] [] [] t187907 = true := by
  decide +kernel
def t187906 : CertTree := (.branch false t209964 [(2,t209965),(6,t209966)])
theorem t187906_ok : checkTreeNode 11 72 13 [1,5,0,9,8,2,0,11,4,3] [12] [] t187906 = true := by
  dsimp only [t187906, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t209964_ok,t209965_ok,t209966_ok]
  decide +kernel
def t187905 : CertTree := (.conflictDup 3 6 7 10)
theorem t187905_ok : checkTreeNode 11 72 13 [1,5,0,9,8,2,11,12,4,3] [] [] t187905 = true := by
  decide +kernel
def t187904 : CertTree := (.conflictDup 2 4 4 7)
theorem t187904_ok : checkTreeNode 11 72 13 [1,5,12,9,8,2,11,0,4,3] [] [] t187904 = true := by
  decide +kernel
def t187903 : CertTree := (.dual 1 [(1,p 0x842018c6)] [])
theorem t187903_ok : checkTreeNode 11 72 13 [1,5,0,9,8,2,11,0,4,3] [12] [] t187903 = true := by
  decide +kernel
def t187902 : CertTree := (.dual 4 [(4,p 0x2108)] [])
theorem t187902_ok : checkTreeNode 11 72 13 [1,5,9,0,8,2,11,12,4,3] [] [] t187902 = true := by
  decide +kernel
def t187901 : CertTree := (.conflictDup 2 4 4 7)
theorem t187901_ok : checkTreeNode 11 72 13 [1,5,9,12,8,2,11,0,4,3] [] [] t187901 = true := by
  decide +kernel
def t187900 : CertTree := (.dual 2 [(2,p 0x4210)] [])
theorem t187900_ok : checkTreeNode 11 72 13 [1,5,9,0,8,2,11,0,4,3] [12] [] t187900 = true := by
  decide +kernel
def t187899 : CertTree := (.conflictDup 3 5 7 10)
theorem t187899_ok : checkTreeNode 11 72 13 [1,5,9,11,8,2,0,12,4,3] [] [] t187899 = true := by
  decide +kernel
def t187898 : CertTree := (.conflictDup 1 3 5 7)
theorem t187898_ok : checkTreeNode 11 72 13 [1,5,9,11,8,2,12,0,4,3] [] [] t187898 = true := by
  decide +kernel
def t187897 : CertTree := (.dual 9999 [(3333,p 0xa9e39cc)] [])
theorem t187897_ok : checkTreeNode 11 72 13 [1,5,9,11,8,2,0,0,4,3] [12] [] t187897 = true := by
  decide +kernel
def t187896 : CertTree := (.conflictDup 4 6 7 9)
theorem t187896_ok : checkTreeNode 11 72 13 [1,5,0,8,12,2,9,10,4,3] [] [] t187896 = true := by
  decide +kernel
def t187895 : CertTree := (.conflictDup 1 3 7 10)
theorem t187895_ok : checkTreeNode 11 72 13 [1,5,12,8,0,2,9,10,4,3] [] [] t187895 = true := by
  decide +kernel
def t187894 : CertTree := (.dual 10001 [(833,p 0x1e39482c418820c2),(834,p 0x1e314824418818c2)] [])
theorem t187894_ok : checkTreeNode 11 72 13 [1,5,0,8,0,2,9,10,4,3] [12] [] t187894 = true := by
  decide +kernel
def t187893 : CertTree := (.branch false t209961 [(2,t209962),(7,t209963)])
theorem t187893_ok : checkTreeNode 11 72 13 [1,5,0,8,10,2,9,0,4,3] [] [] t187893 = true := by
  dsimp only [t187893, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t209961_ok,t209962_ok,t209963_ok]
  decide +kernel
def t187892 : CertTree := (.conflictDup 0 3 7 9)
theorem t187892_ok : checkTreeNode 11 72 13 [1,5,10,8,0,2,9,12,4,3] [] [] t187892 = true := by
  decide +kernel
def t187891 : CertTree := (.conflictDup 1 4 4 7)
theorem t187891_ok : checkTreeNode 11 72 13 [1,5,10,8,12,2,9,0,4,3] [] [] t187891 = true := by
  decide +kernel
def t187890 : CertTree := (.branch false t209958 [(4,t209959),(7,t209960)])
theorem t187890_ok : checkTreeNode 11 72 13 [1,5,10,8,0,2,9,0,4,3] [12] [] t187890 = true := by
  dsimp only [t187890, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t209958_ok,t209959_ok,t209960_ok]
  decide +kernel
def t187889 : CertTree := (.dual 10001 [(833,p 0x1e39482c418820c2),(834,p 0x1e314824418818c2)] [])
theorem t187889_ok : checkTreeNode 11 72 13 [1,5,0,8,0,2,9,12,4,3] [10] [] t187889 = true := by
  decide +kernel
def t187888 : CertTree := (.dual 1 [(1,p 0x842018c6)] [])
theorem t187888_ok : checkTreeNode 11 72 13 [1,5,0,8,12,2,9,0,4,3] [10] [] t187888 = true := by
  decide +kernel
def t187887 : CertTree := (.branch false t209955 [(4,t209956),(7,t209957)])
theorem t187887_ok : checkTreeNode 11 72 13 [1,5,12,8,0,2,9,0,4,3] [10] [] t187887 = true := by
  dsimp only [t187887, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t209955_ok,t209956_ok,t209957_ok]
  decide +kernel
def t187886 : CertTree := (.dual 30 [(1,p 0x2a520e290622394834518828c2),(2,p 0x2a520e21061e31482c418820c2),(2,p 0x29081a29481c318818c2),(1,p 0x294a)] [])
theorem t187886_ok : checkTreeNode 11 72 13 [1,5,0,8,0,2,9,0,4,3] [12,10] [] t187886 = true := by
  decide +kernel
def t187885 : CertTree := (.branch false t209952 [(2,t209953),(7,t209954)])
theorem t187885_ok : checkTreeNode 11 72 13 [1,5,0,8,9,2,10,0,4,3] [] [] t187885 = true := by
  dsimp only [t187885, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t209952_ok,t209953_ok,t209954_ok]
  decide +kernel
def t187884 : CertTree := (.conflictDup 3 6 7 10)
theorem t187884_ok : checkTreeNode 11 72 13 [1,5,10,8,9,2,0,12,4,3] [] [] t187884 = true := by
  decide +kernel
def t187883 : CertTree := (.conflictDup 1 4 4 7)
theorem t187883_ok : checkTreeNode 11 72 13 [1,5,10,8,9,2,12,0,4,3] [] [] t187883 = true := by
  decide +kernel
def t187882 : CertTree := (.dual 9999 [(3333,p 0xa9e39cc)] [])
theorem t187882_ok : checkTreeNode 11 72 13 [1,5,10,8,9,2,0,0,4,3] [12] [] t187882 = true := by
  decide +kernel
def t187881 : CertTree := (.branch false t209949 [(4,t209950),(7,t209951)])
theorem t187881_ok : checkTreeNode 11 72 13 [1,5,11,8,0,2,10,0,4,3] [9] [] t187881 = true := by
  dsimp only [t187881, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t209949_ok,t209950_ok,t209951_ok]
  decide +kernel
def t187880 : CertTree := (.conflictDup 1 4 5 8)
theorem t187880_ok : checkTreeNode 11 72 13 [1,5,8,10,0,2,9,12,4,3] [] [] t187880 = true := by
  decide +kernel
def t187879 : CertTree := (.conflictDup 1 4 4 7)
theorem t187879_ok : checkTreeNode 11 72 13 [1,5,8,10,12,2,9,0,4,3] [] [] t187879 = true := by
  decide +kernel
def t187878 : CertTree := (.dual 10000 [(3333,p 0xa420314a),(3334,p 0x294a)] [])
theorem t187878_ok : checkTreeNode 11 72 13 [1,5,8,10,0,2,9,0,4,3] [12] [] t187878 = true := by
  decide +kernel
def t187877 : CertTree := (.conflictDup 3 5 7 10)
theorem t187877_ok : checkTreeNode 11 72 13 [1,5,8,10,9,2,0,12,4,3] [] [] t187877 = true := by
  decide +kernel
def t187876 : CertTree := (.conflictDup 0 3 5 7)
theorem t187876_ok : checkTreeNode 11 72 13 [1,5,8,10,9,2,12,0,4,3] [] [] t187876 = true := by
  decide +kernel
def t187875 : CertTree := (.dual 9999 [(3333,p 0xa9e39cc)] [])
theorem t187875_ok : checkTreeNode 11 72 13 [1,5,8,10,9,2,0,0,4,3] [12] [] t187875 = true := by
  decide +kernel
def t187874 : CertTree := (.advance 1 3 t209948)
theorem t187874_ok : checkTreeNode 11 72 13 [1,5,8,9,10,2,0,11,4,3] [] [] t187874 = true := by
  dsimp only [t187874, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t209948_ok]
  decide +kernel
def t157111 : CertTree := (.advance 7 9 t187943)
theorem t157111_ok : checkTreeNode 11 72 12 [1,5,0,10,0,2,9,8,4,3] [] [] t157111 = true := by
  dsimp only [t157111, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t187943_ok]
  decide +kernel
def t157110 : CertTree := (.advance 7 9 t187942)
theorem t157110_ok : checkTreeNode 11 72 12 [1,5,0,10,9,2,0,8,4,3] [] [] t157110 = true := by
  dsimp only [t157110, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t187942_ok]
  decide +kernel
def t157109 : CertTree := (.conflictDup 4 6 7 9)
theorem t157109_ok : checkTreeNode 11 72 12 [1,5,0,0,11,2,8,9,4,3] [] [] t157109 = true := by
  decide +kernel
def t157108 : CertTree := (.branch false t187939 [(2,t187940),(4,t187941)])
theorem t157108_ok : checkTreeNode 11 72 12 [1,5,0,11,0,2,8,9,4,3] [] [] t157108 = true := by
  dsimp only [t157108, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t187939_ok,t187940_ok,t187941_ok]
  decide +kernel
def t157107 : CertTree := (.conflictDup 1 3 7 10)
theorem t157107_ok : checkTreeNode 11 72 12 [1,5,11,0,0,2,8,9,4,3] [] [] t157107 = true := by
  decide +kernel
def t157106 : CertTree := (.dual 30 [(1,p 0x44f34518828c2),(2,p 0x3cd2c418820c2),(2,p 0x34b1c318818c2),(1,p 0x162108)] [])
theorem t157106_ok : checkTreeNode 11 72 12 [1,5,0,0,0,2,8,9,4,3] [11] [] t157106 = true := by
  decide +kernel
def t157105 : CertTree := (.branch false t187935 [(2,t187936),(3,t187937),(7,t187938)])
theorem t157105_ok : checkTreeNode 11 72 12 [1,5,0,0,9,2,8,0,4,3] [] [] t157105 = true := by
  dsimp only [t157105, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t187935_ok,t187936_ok,t187937_ok,t187938_ok]
  decide +kernel
def t157104 : CertTree := (.branch false t187932 [(2,t187933),(4,t187934)])
theorem t157104_ok : checkTreeNode 11 72 12 [1,5,0,9,0,2,8,11,4,3] [] [] t157104 = true := by
  dsimp only [t157104, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t187932_ok,t187933_ok,t187934_ok]
  decide +kernel
def t157103 : CertTree := (.branch false t187929 [(2,t187930),(7,t187931)])
theorem t157103_ok : checkTreeNode 11 72 12 [1,5,0,9,11,2,8,0,4,3] [] [] t157103 = true := by
  dsimp only [t157103, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t187929_ok,t187930_ok,t187931_ok]
  decide +kernel
def t157102 : CertTree := (.branch false t187926 [(4,t187927),(7,t187928)])
theorem t157102_ok : checkTreeNode 11 72 12 [1,5,11,9,0,2,8,0,4,3] [] [] t157102 = true := by
  dsimp only [t157102, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t187926_ok,t187927_ok,t187928_ok]
  decide +kernel
def t157101 : CertTree := (.branch false t187922 [(2,t187923),(4,t187924),(7,t187925)])
theorem t157101_ok : checkTreeNode 11 72 12 [1,5,0,9,0,2,8,0,4,3] [11] [] t157101 = true := by
  dsimp only [t157101, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t187922_ok,t187923_ok,t187924_ok,t187925_ok]
  decide +kernel
def t157100 : CertTree := (.conflictDup 0 3 7 9)
theorem t157100_ok : checkTreeNode 11 72 12 [1,5,9,0,0,2,8,11,4,3] [] [] t157100 = true := by
  decide +kernel
def t157099 : CertTree := (.branch false t187919 [(3,t187920),(7,t187921)])
theorem t157099_ok : checkTreeNode 11 72 12 [1,5,9,0,11,2,8,0,4,3] [] [] t157099 = true := by
  dsimp only [t157099, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t187919_ok,t187920_ok,t187921_ok]
  decide +kernel
def t157098 : CertTree := (.branch false t187916 [(4,t187917),(7,t187918)])
theorem t157098_ok : checkTreeNode 11 72 12 [1,5,9,11,0,2,8,0,4,3] [] [] t157098 = true := by
  dsimp only [t157098, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t187916_ok,t187917_ok,t187918_ok]
  decide +kernel
def t157097 : CertTree := (.dual 2 [(1,p 0x25081a2108)] [])
theorem t157097_ok : checkTreeNode 11 72 12 [1,5,9,0,0,2,8,0,4,3] [11] [] t157097 = true := by
  decide +kernel
def t157096 : CertTree := (.conflictDup 5 7 7 9)
theorem t157096_ok : checkTreeNode 11 72 12 [1,5,0,0,8,2,11,9,4,3] [] [] t157096 = true := by
  decide +kernel
def t157095 : CertTree := (.branch false t187913 [(2,t187914),(6,t187915)])
theorem t157095_ok : checkTreeNode 11 72 12 [1,5,0,11,8,2,0,9,4,3] [] [] t157095 = true := by
  dsimp only [t157095, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t187913_ok,t187914_ok,t187915_ok]
  decide +kernel
def t157094 : CertTree := (.conflictDup 1 3 7 10)
theorem t157094_ok : checkTreeNode 11 72 12 [1,5,11,0,8,2,0,9,4,3] [] [] t157094 = true := by
  decide +kernel
def t157093 : CertTree := (.dual 10000 [(1667,p 0x111ce60e728d1c318818c2),(1666,p 0x78e730b1c318818c2)] [])
theorem t157093_ok : checkTreeNode 11 72 12 [1,5,0,0,8,2,0,9,4,3] [11] [] t157093 = true := by
  decide +kernel
def t157092 : CertTree := (.branch false t187909 [(2,t187910),(3,t187911),(7,t187912)])
theorem t157092_ok : checkTreeNode 11 72 12 [1,5,0,0,8,2,9,0,4,3] [] [] t157092 = true := by
  dsimp only [t157092, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t187909_ok,t187910_ok,t187911_ok,t187912_ok]
  decide +kernel
def t157091 : CertTree := (.branch false t187906 [(2,t187907),(6,t187908)])
theorem t157091_ok : checkTreeNode 11 72 12 [1,5,0,9,8,2,0,11,4,3] [] [] t157091 = true := by
  dsimp only [t157091, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t187906_ok,t187907_ok,t187908_ok]
  decide +kernel
def t157090 : CertTree := (.branch false t187903 [(2,t187904),(7,t187905)])
theorem t157090_ok : checkTreeNode 11 72 12 [1,5,0,9,8,2,11,0,4,3] [] [] t157090 = true := by
  dsimp only [t157090, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t187903_ok,t187904_ok,t187905_ok]
  decide +kernel
def t157089 : CertTree := (.conflictDup 0 3 3 5)
theorem t157089_ok : checkTreeNode 11 72 12 [1,5,11,9,8,2,0,0,4,3] [] [] t157089 = true := by
  decide +kernel
def t157088 : CertTree := (.dual 4 [(1,p 0xa9e39cc1c318818c2),(1,p 0x113c739818c6)] [])
theorem t157088_ok : checkTreeNode 11 72 12 [1,5,0,9,8,2,0,0,4,3] [11] [] t157088 = true := by
  decide +kernel
def t157087 : CertTree := (.conflictDup 0 3 7 9)
theorem t157087_ok : checkTreeNode 11 72 12 [1,5,9,0,8,2,0,11,4,3] [] [] t157087 = true := by
  decide +kernel
def t157086 : CertTree := (.branch false t187900 [(3,t187901),(7,t187902)])
theorem t157086_ok : checkTreeNode 11 72 12 [1,5,9,0,8,2,11,0,4,3] [] [] t157086 = true := by
  dsimp only [t157086, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t187900_ok,t187901_ok,t187902_ok]
  decide +kernel
def t157085 : CertTree := (.branch false t187897 [(6,t187898),(7,t187899)])
theorem t157085_ok : checkTreeNode 11 72 12 [1,5,9,11,8,2,0,0,4,3] [] [] t157085 = true := by
  dsimp only [t157085, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t187897_ok,t187898_ok,t187899_ok]
  decide +kernel
def t157084 : CertTree := (.dual 10000 [(3333,p 0x153c73982908),(3334,p 0x739c2108)] [])
theorem t157084_ok : checkTreeNode 11 72 12 [1,5,9,0,8,2,0,0,4,3] [11] [] t157084 = true := by
  decide +kernel
def t157083 : CertTree := (.conflictDup 4 6 7 9)
theorem t157083_ok : checkTreeNode 11 72 12 [1,5,0,8,11,2,10,9,4,3] [] [] t157083 = true := by
  decide +kernel
def t157082 : CertTree := (.conflictDup 1 3 7 10)
theorem t157082_ok : checkTreeNode 11 72 12 [1,5,11,8,0,2,10,9,4,3] [] [] t157082 = true := by
  decide +kernel
def t157081 : CertTree := (.dual 8 [(2,p 0x1a314824318818c2)] [])
theorem t157081_ok : checkTreeNode 11 72 12 [1,5,0,8,0,2,10,9,4,3] [11] [] t157081 = true := by
  decide +kernel
def t157080 : CertTree := (.conflictDup 5 7 7 9)
theorem t157080_ok : checkTreeNode 11 72 12 [1,5,0,8,10,2,11,9,4,3] [] [] t157080 = true := by
  decide +kernel
def t157079 : CertTree := (.conflictDup 1 3 7 10)
theorem t157079_ok : checkTreeNode 11 72 12 [1,5,11,8,10,2,0,9,4,3] [] [] t157079 = true := by
  decide +kernel
def t157078 : CertTree := (.dual 4 [(1,p 0x1e39cc1c318818c2),(1,p 0x3c739818c6)] [])
theorem t157078_ok : checkTreeNode 11 72 12 [1,5,0,8,10,2,0,9,4,3] [11] [] t157078 = true := by
  decide +kernel
def t157077 : CertTree := (.conflictDup 5 7 7 9)
theorem t157077_ok : checkTreeNode 11 72 12 [1,5,0,8,0,2,11,9,4,3] [10] [] t157077 = true := by
  decide +kernel
def t157076 : CertTree := (.conflictDup 4 6 7 9)
theorem t157076_ok : checkTreeNode 11 72 12 [1,5,0,8,11,2,0,9,4,3] [10] [] t157076 = true := by
  decide +kernel
def t157075 : CertTree := (.conflictDup 1 3 7 10)
theorem t157075_ok : checkTreeNode 11 72 12 [1,5,11,8,0,2,0,9,4,3] [10] [] t157075 = true := by
  decide +kernel
def t157074 : CertTree := (.dual 30 [(1,p 0x1528e622394834518828c2),(2,p 0x1520e61e31482c418820c2),(2,p 0xf1ce61a29481c318818c2),(1,p 0x739c294a)] [])
theorem t157074_ok : checkTreeNode 11 72 12 [1,5,0,8,0,2,0,9,4,3] [11,10] [] t157074 = true := by
  decide +kernel
def t157073 : CertTree := (.branch false t187894 [(2,t187895),(4,t187896)])
theorem t157073_ok : checkTreeNode 11 72 12 [1,5,0,8,0,2,9,10,4,3] [] [] t157073 = true := by
  dsimp only [t157073, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t187894_ok,t187895_ok,t187896_ok]
  decide +kernel
def t157072 : CertTree := (.advance 4 6 t187893)
theorem t157072_ok : checkTreeNode 11 72 12 [1,5,0,8,10,2,9,0,4,3] [] [] t157072 = true := by
  dsimp only [t157072, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t187893_ok]
  decide +kernel
def t157071 : CertTree := (.branch false t187890 [(4,t187891),(7,t187892)])
theorem t157071_ok : checkTreeNode 11 72 12 [1,5,10,8,0,2,9,0,4,3] [] [] t157071 = true := by
  dsimp only [t157071, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t187890_ok,t187891_ok,t187892_ok]
  decide +kernel
def t157070 : CertTree := (.branch false t187886 [(2,t187887),(4,t187888),(7,t187889)])
theorem t157070_ok : checkTreeNode 11 72 12 [1,5,0,8,0,2,9,0,4,3] [10] [] t157070 = true := by
  dsimp only [t157070, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t187886_ok,t187887_ok,t187888_ok,t187889_ok]
  decide +kernel
def t157069 : CertTree := (.advance 5 7 t187885)
theorem t157069_ok : checkTreeNode 11 72 12 [1,5,0,8,9,2,10,0,4,3] [] [] t157069 = true := by
  dsimp only [t157069, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t187885_ok]
  decide +kernel
def t157068 : CertTree := (.branch false t187882 [(6,t187883),(7,t187884)])
theorem t157068_ok : checkTreeNode 11 72 12 [1,5,10,8,9,2,0,0,4,3] [] [] t157068 = true := by
  dsimp only [t157068, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t187882_ok,t187883_ok,t187884_ok]
  decide +kernel
def t157067 : CertTree := (.conflictDup 0 3 7 9)
theorem t157067_ok : checkTreeNode 11 72 12 [1,5,9,8,0,2,10,11,4,3] [] [] t157067 = true := by
  decide +kernel
def t157066 : CertTree := (.conflictDup 0 4 4 7)
theorem t157066_ok : checkTreeNode 11 72 12 [1,5,9,8,11,2,10,0,4,3] [] [] t157066 = true := by
  decide +kernel
def t157065 : CertTree := (.dual 2 [(1,p 0x9420314a)] [])
theorem t157065_ok : checkTreeNode 11 72 12 [1,5,9,8,0,2,10,0,4,3] [11] [] t157065 = true := by
  decide +kernel
def t157064 : CertTree := (.conflictDup 3 5 7 10)
theorem t157064_ok : checkTreeNode 11 72 12 [1,5,9,8,10,2,0,11,4,3] [] [] t157064 = true := by
  decide +kernel
def t157063 : CertTree := (.conflictDup 0 4 4 7)
theorem t157063_ok : checkTreeNode 11 72 12 [1,5,9,8,10,2,11,0,4,3] [] [] t157063 = true := by
  decide +kernel
def t157062 : CertTree := (.dual 9 [(1,p 0x153c739839ca),(2,p 0xa9e39cc)] [])
theorem t157062_ok : checkTreeNode 11 72 12 [1,5,9,8,10,2,0,0,4,3] [11] [] t157062 = true := by
  decide +kernel
def t157061 : CertTree := (.dual 10002 [(1667,p 0x1e314824418820c2),(833,p 0x314a)] [])
theorem t157061_ok : checkTreeNode 11 72 12 [1,5,0,8,0,2,11,10,4,3] [9] [] t157061 = true := by
  decide +kernel
def t157060 : CertTree := (.dual 4 [(1,p 0x1e39cc1c318818c2),(1,p 0x3c739818c6)] [])
theorem t157060_ok : checkTreeNode 11 72 12 [1,5,0,8,11,2,0,10,4,3] [9] [] t157060 = true := by
  decide +kernel
def t157059 : CertTree := (.conflictDup 0 3 7 10)
theorem t157059_ok : checkTreeNode 11 72 12 [1,5,11,8,0,2,0,10,4,3] [9] [] t157059 = true := by
  decide +kernel
def t157058 : CertTree := (.dual 30 [(1,p 0x1528e622394834518828c2),(2,p 0x1520e61e31482c418820c2),(2,p 0xf1ce61a29481c318818c2),(1,p 0x739c294a)] [])
theorem t157058_ok : checkTreeNode 11 72 12 [1,5,0,8,0,2,0,10,4,3] [11,9] [] t157058 = true := by
  decide +kernel
def t157057 : CertTree := (.dual 10002 [(1667,p 0x1e314824418820c2),(833,p 0x314a)] [])
theorem t157057_ok : checkTreeNode 11 72 12 [1,5,0,8,0,2,10,11,4,3] [9] [] t157057 = true := by
  decide +kernel
def t157056 : CertTree := (.dual 1 [(1,p 0x842018c6)] [])
theorem t157056_ok : checkTreeNode 11 72 12 [1,5,0,8,11,2,10,0,4,3] [9] [] t157056 = true := by
  decide +kernel
def t157055 : CertTree := (.advance 5 7 t187881)
theorem t157055_ok : checkTreeNode 11 72 12 [1,5,11,8,0,2,10,0,4,3] [9] [] t157055 = true := by
  dsimp only [t157055, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t187881_ok]
  decide +kernel
def t157054 : CertTree := (.dual 30 [(1,p 0x2a520e290622394834518828c2),(2,p 0x2a520e21061e31482c418820c2),(2,p 0x29081a29481c318818c2),(1,p 0x294a)] [])
theorem t157054_ok : checkTreeNode 11 72 12 [1,5,0,8,0,2,10,0,4,3] [11,9] [] t157054 = true := by
  decide +kernel
def t157053 : CertTree := (.branch false t187878 [(4,t187879),(7,t187880)])
theorem t157053_ok : checkTreeNode 11 72 12 [1,5,8,10,0,2,9,0,4,3] [] [] t157053 = true := by
  dsimp only [t157053, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t187878_ok,t187879_ok,t187880_ok]
  decide +kernel
def t157052 : CertTree := (.branch false t187875 [(6,t187876),(7,t187877)])
theorem t157052_ok : checkTreeNode 11 72 12 [1,5,8,10,9,2,0,0,4,3] [] [] t157052 = true := by
  dsimp only [t157052, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t187875_ok,t187876_ok,t187877_ok]
  decide +kernel
def t157051 : CertTree := (.conflictDup 0 4 5 8)
theorem t157051_ok : checkTreeNode 11 72 12 [1,5,8,9,0,2,10,11,4,3] [] [] t157051 = true := by
  decide +kernel
def t157050 : CertTree := (.conflictDup 0 4 4 7)
theorem t157050_ok : checkTreeNode 11 72 12 [1,5,8,9,11,2,10,0,4,3] [] [] t157050 = true := by
  decide +kernel
def t157049 : CertTree := (.dual 9998 [(833,p 0x2a520e29061e3948),(2500,p 0x8420314a)] [])
theorem t157049_ok : checkTreeNode 11 72 12 [1,5,8,9,0,2,10,0,4,3] [11] [] t157049 = true := by
  decide +kernel
def t157048 : CertTree := (.advance 4 6 t187874)
theorem t157048_ok : checkTreeNode 11 72 12 [1,5,8,9,10,2,0,11,4,3] [] [] t157048 = true := by
  dsimp only [t157048, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t187874_ok]
  decide +kernel
def t157047 : CertTree := (.conflictDup 1 3 5 7)
theorem t157047_ok : checkTreeNode 11 72 12 [1,5,8,9,10,2,11,0,4,3] [] [] t157047 = true := by
  decide +kernel
def t157046 : CertTree := (.dual 9 [(1,p 0x153c739839ca),(2,p 0xa9e39cc)] [])
theorem t157046_ok : checkTreeNode 11 72 12 [1,5,8,9,10,2,0,0,4,3] [11] [] t157046 = true := by
  decide +kernel
def t120061 : CertTree := (.conflictDup 4 6 7 9)
theorem t120061_ok : checkTreeNode 11 72 11 [1,5,0,0,10,2,9,8,4,3] [] [] t120061 = true := by
  decide +kernel
def t120060 : CertTree := (.advance 5 7 t157111)
theorem t120060_ok : checkTreeNode 11 72 11 [1,5,0,10,0,2,9,8,4,3] [] [] t120060 = true := by
  dsimp only [t120060, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t157111_ok]
  decide +kernel
def t120059 : CertTree := (.conflictDup 1 3 7 10)
theorem t120059_ok : checkTreeNode 11 72 11 [1,5,10,0,0,2,9,8,4,3] [] [] t120059 = true := by
  decide +kernel
def t120058 : CertTree := (.dual 30 [(1,p 0x44f34518828c2),(2,p 0x3cd2c418820c2),(2,p 0x34b1c318818c2),(1,p 0x162108)] [])
theorem t120058_ok : checkTreeNode 11 72 11 [1,5,0,0,0,2,9,8,4,3] [10] [] t120058 = true := by
  decide +kernel
def t120057 : CertTree := (.conflictDup 5 7 7 9)
theorem t120057_ok : checkTreeNode 11 72 11 [1,5,0,0,9,2,10,8,4,3] [] [] t120057 = true := by
  decide +kernel
def t120056 : CertTree := (.advance 4 6 t157110)
theorem t120056_ok : checkTreeNode 11 72 11 [1,5,0,10,9,2,0,8,4,3] [] [] t120056 = true := by
  dsimp only [t120056, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t157110_ok]
  decide +kernel
def t120055 : CertTree := (.conflictDup 1 3 7 10)
theorem t120055_ok : checkTreeNode 11 72 11 [1,5,10,0,9,2,0,8,4,3] [] [] t120055 = true := by
  decide +kernel
def t120054 : CertTree := (.dual 10001 [(1429,p 0x1120e60e728d24318818c2),(1428,p 0x78e730b1c318818c2)] [])
theorem t120054_ok : checkTreeNode 11 72 11 [1,5,0,0,9,2,0,8,4,3] [10] [] t120054 = true := by
  decide +kernel
def t120053 : CertTree := (.conflictDup 5 7 7 9)
theorem t120053_ok : checkTreeNode 11 72 11 [1,5,0,9,0,2,10,8,4,3] [] [] t120053 = true := by
  decide +kernel
def t120052 : CertTree := (.conflictDup 4 6 7 9)
theorem t120052_ok : checkTreeNode 11 72 11 [1,5,0,9,10,2,0,8,4,3] [] [] t120052 = true := by
  decide +kernel
def t120051 : CertTree := (.conflictDup 1 3 7 10)
theorem t120051_ok : checkTreeNode 11 72 11 [1,5,10,9,0,2,0,8,4,3] [] [] t120051 = true := by
  decide +kernel
def t120050 : CertTree := (.dual 2 [(1,p 0x1e39cc18a50e18c4)] [])
theorem t120050_ok : checkTreeNode 11 72 11 [1,5,0,9,0,2,0,8,4,3] [10] [] t120050 = true := by
  decide +kernel
def t120049 : CertTree := (.branch false t157106 [(2,t157107),(3,t157108),(4,t157109)])
theorem t120049_ok : checkTreeNode 11 72 11 [1,5,0,0,0,2,8,9,4,3] [] [] t120049 = true := by
  dsimp only [t120049, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t157106_ok,t157107_ok,t157108_ok,t157109_ok]
  decide +kernel
def t120048 : CertTree := (.advance 4 6 t157105)
theorem t120048_ok : checkTreeNode 11 72 11 [1,5,0,0,9,2,8,0,4,3] [] [] t120048 = true := by
  dsimp only [t120048, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t157105_ok]
  decide +kernel
def t120047 : CertTree := (.branch false t157101 [(2,t157102),(4,t157103),(7,t157104)])
theorem t120047_ok : checkTreeNode 11 72 11 [1,5,0,9,0,2,8,0,4,3] [] [] t120047 = true := by
  dsimp only [t120047, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t157101_ok,t157102_ok,t157103_ok,t157104_ok]
  decide +kernel
def t120046 : CertTree := (.branch false t157097 [(3,t157098),(4,t157099),(7,t157100)])
theorem t120046_ok : checkTreeNode 11 72 11 [1,5,9,0,0,2,8,0,4,3] [] [] t120046 = true := by
  dsimp only [t120046, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t157097_ok,t157098_ok,t157099_ok,t157100_ok]
  decide +kernel
def t120045 : CertTree := (.branch false t157093 [(2,t157094),(3,t157095),(6,t157096)])
theorem t120045_ok : checkTreeNode 11 72 11 [1,5,0,0,8,2,0,9,4,3] [] [] t120045 = true := by
  dsimp only [t120045, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t157093_ok,t157094_ok,t157095_ok,t157096_ok]
  decide +kernel
def t120044 : CertTree := (.advance 5 7 t157092)
theorem t120044_ok : checkTreeNode 11 72 11 [1,5,0,0,8,2,9,0,4,3] [] [] t120044 = true := by
  dsimp only [t120044, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t157092_ok]
  decide +kernel
def t120043 : CertTree := (.branch false t157088 [(2,t157089),(6,t157090),(7,t157091)])
theorem t120043_ok : checkTreeNode 11 72 11 [1,5,0,9,8,2,0,0,4,3] [] [] t120043 = true := by
  dsimp only [t120043, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t157088_ok,t157089_ok,t157090_ok,t157091_ok]
  decide +kernel
def t120042 : CertTree := (.branch false t157084 [(3,t157085),(6,t157086),(7,t157087)])
theorem t120042_ok : checkTreeNode 11 72 11 [1,5,9,0,8,2,0,0,4,3] [] [] t120042 = true := by
  dsimp only [t120042, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t157084_ok,t157085_ok,t157086_ok,t157087_ok]
  decide +kernel
def t120041 : CertTree := (.branch false t157081 [(2,t157082),(4,t157083)])
theorem t120041_ok : checkTreeNode 11 72 11 [1,5,0,8,0,2,10,9,4,3] [] [] t120041 = true := by
  dsimp only [t120041, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t157081_ok,t157082_ok,t157083_ok]
  decide +kernel
def t120040 : CertTree := (.branch false t157078 [(2,t157079),(6,t157080)])
theorem t120040_ok : checkTreeNode 11 72 11 [1,5,0,8,10,2,0,9,4,3] [] [] t120040 = true := by
  dsimp only [t120040, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t157078_ok,t157079_ok,t157080_ok]
  decide +kernel
def t120039 : CertTree := (.conflictDup 0 3 7 10)
theorem t120039_ok : checkTreeNode 11 72 11 [1,5,10,8,0,2,0,9,4,3] [] [] t120039 = true := by
  decide +kernel
def t120038 : CertTree := (.branch false t157074 [(2,t157075),(4,t157076),(6,t157077)])
theorem t120038_ok : checkTreeNode 11 72 11 [1,5,0,8,0,2,0,9,4,3] [10] [] t120038 = true := by
  dsimp only [t120038, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t157074_ok,t157075_ok,t157076_ok,t157077_ok]
  decide +kernel
def t120037 : CertTree := (.advance 5 7 t157073)
theorem t120037_ok : checkTreeNode 11 72 11 [1,5,0,8,0,2,9,10,4,3] [] [] t120037 = true := by
  dsimp only [t120037, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t157073_ok]
  decide +kernel
def t120036 : CertTree := (.advance 5 7 t157072)
theorem t120036_ok : checkTreeNode 11 72 11 [1,5,0,8,10,2,9,0,4,3] [] [] t120036 = true := by
  dsimp only [t120036, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t157072_ok]
  decide +kernel
def t120035 : CertTree := (.advance 5 7 t157071)
theorem t120035_ok : checkTreeNode 11 72 11 [1,5,10,8,0,2,9,0,4,3] [] [] t120035 = true := by
  dsimp only [t120035, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t157071_ok]
  decide +kernel
def t120034 : CertTree := (.advance 5 7 t157070)
theorem t120034_ok : checkTreeNode 11 72 11 [1,5,0,8,0,2,9,0,4,3] [10] [] t120034 = true := by
  dsimp only [t120034, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t157070_ok]
  decide +kernel
def t120033 : CertTree := (.conflictDup 3 5 7 10)
theorem t120033_ok : checkTreeNode 11 72 11 [1,5,0,8,9,2,0,10,4,3] [] [] t120033 = true := by
  decide +kernel
def t120032 : CertTree := (.advance 4 6 t157069)
theorem t120032_ok : checkTreeNode 11 72 11 [1,5,0,8,9,2,10,0,4,3] [] [] t120032 = true := by
  dsimp only [t120032, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t157069_ok]
  decide +kernel
def t120031 : CertTree := (.advance 4 6 t157068)
theorem t120031_ok : checkTreeNode 11 72 11 [1,5,10,8,9,2,0,0,4,3] [] [] t120031 = true := by
  dsimp only [t120031, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t157068_ok]
  decide +kernel
def t120030 : CertTree := (.dual 4 [(1,p 0xa9e39cc1c318818c2),(1,p 0x113c739818c6)] [])
theorem t120030_ok : checkTreeNode 11 72 11 [1,5,0,8,9,2,0,0,4,3] [10] [] t120030 = true := by
  decide +kernel
def t120029 : CertTree := (.conflictDup 2 4 7 10)
theorem t120029_ok : checkTreeNode 11 72 11 [1,5,9,8,0,2,0,10,4,3] [] [] t120029 = true := by
  decide +kernel
def t120028 : CertTree := (.branch false t157065 [(4,t157066),(7,t157067)])
theorem t120028_ok : checkTreeNode 11 72 11 [1,5,9,8,0,2,10,0,4,3] [] [] t120028 = true := by
  dsimp only [t120028, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t157065_ok,t157066_ok,t157067_ok]
  decide +kernel
def t120027 : CertTree := (.branch false t157062 [(6,t157063),(7,t157064)])
theorem t120027_ok : checkTreeNode 11 72 11 [1,5,9,8,10,2,0,0,4,3] [] [] t120027 = true := by
  dsimp only [t120027, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t157062_ok,t157063_ok,t157064_ok]
  decide +kernel
def t120026 : CertTree := (.dual 3 [(1,p 0x54f1ce61a2948)] [])
theorem t120026_ok : checkTreeNode 11 72 11 [1,5,9,8,0,2,0,0,4,3] [10] [] t120026 = true := by
  decide +kernel
def t120025 : CertTree := (.branch false t157058 [(2,t157059),(4,t157060),(6,t157061)])
theorem t120025_ok : checkTreeNode 11 72 11 [1,5,0,8,0,2,0,10,4,3] [9] [] t120025 = true := by
  dsimp only [t120025, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t157058_ok,t157059_ok,t157060_ok,t157061_ok]
  decide +kernel
def t120024 : CertTree := (.branch false t157054 [(2,t157055),(4,t157056),(7,t157057)])
theorem t120024_ok : checkTreeNode 11 72 11 [1,5,0,8,0,2,10,0,4,3] [9] [] t120024 = true := by
  dsimp only [t120024, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t157054_ok,t157055_ok,t157056_ok,t157057_ok]
  decide +kernel
def t120023 : CertTree := (.dual 4 [(1,p 0xa9e39cc1c318818c2),(1,p 0x113c739818c6)] [])
theorem t120023_ok : checkTreeNode 11 72 11 [1,5,0,8,10,2,0,0,4,3] [9] [] t120023 = true := by
  decide +kernel
def t120022 : CertTree := (.dual 3 [(1,p 0x54f1ce61a2948)] [])
theorem t120022_ok : checkTreeNode 11 72 11 [1,5,10,8,0,2,0,0,4,3] [9] [] t120022 = true := by
  decide +kernel
def t120021 : CertTree := (.dual 30 [(1,p 0x55528e622394834518828c2),(2,p 0x55520e61e31482c418820c2),(2,p 0x54f1ce61a29481c318818c2),(1,p 0x739c294a)] [])
theorem t120021_ok : checkTreeNode 11 72 11 [1,5,0,8,0,2,0,0,4,3] [10,9] [] t120021 = true := by
  decide +kernel
def t120020 : CertTree := (.conflictDup 0 3 7 9)
theorem t120020_ok : checkTreeNode 11 72 11 [1,5,8,0,0,2,9,10,4,3] [] [] t120020 = true := by
  decide +kernel
def t120019 : CertTree := (.dual 2 [(1,p 0x94202108),(1,p 0x2108)] [])
theorem t120019_ok : checkTreeNode 11 72 11 [1,5,8,0,10,2,9,0,4,3] [] [] t120019 = true := by
  decide +kernel
def t120018 : CertTree := (.advance 5 7 t157053)
theorem t120018_ok : checkTreeNode 11 72 11 [1,5,8,10,0,2,9,0,4,3] [] [] t120018 = true := by
  dsimp only [t120018, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t157053_ok]
  decide +kernel
def t120017 : CertTree := (.dual 4 [(1,p 0x54841c6922106),(2,p 0x162108)] [])
theorem t120017_ok : checkTreeNode 11 72 11 [1,5,8,0,0,2,9,0,4,3] [10] [] t120017 = true := by
  decide +kernel
def t120016 : CertTree := (.conflictDup 0 3 7 9)
theorem t120016_ok : checkTreeNode 11 72 11 [1,5,8,0,9,2,0,10,4,3] [] [] t120016 = true := by
  decide +kernel
def t120015 : CertTree := (.dual 2 [(1,p 0x94202108),(1,p 0x2108)] [])
theorem t120015_ok : checkTreeNode 11 72 11 [1,5,8,0,9,2,10,0,4,3] [] [] t120015 = true := by
  decide +kernel
def t120014 : CertTree := (.advance 4 6 t157052)
theorem t120014_ok : checkTreeNode 11 72 11 [1,5,8,10,9,2,0,0,4,3] [] [] t120014 = true := by
  dsimp only [t120014, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t157052_ok]
  decide +kernel
def t120013 : CertTree := (.dual 10000 [(3333,p 0x153c73982908),(3334,p 0x739c2108)] [])
theorem t120013_ok : checkTreeNode 11 72 11 [1,5,8,0,9,2,0,0,4,3] [10] [] t120013 = true := by
  decide +kernel
def t120012 : CertTree := (.conflictDup 2 4 7 10)
theorem t120012_ok : checkTreeNode 11 72 11 [1,5,8,9,0,2,0,10,4,3] [] [] t120012 = true := by
  decide +kernel
def t120011 : CertTree := (.branch false t157049 [(4,t157050),(7,t157051)])
theorem t120011_ok : checkTreeNode 11 72 11 [1,5,8,9,0,2,10,0,4,3] [] [] t120011 = true := by
  dsimp only [t120011, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t157049_ok,t157050_ok,t157051_ok]
  decide +kernel
def t120010 : CertTree := (.branch false t157046 [(6,t157047),(7,t157048)])
theorem t120010_ok : checkTreeNode 11 72 11 [1,5,8,9,10,2,0,0,4,3] [] [] t120010 = true := by
  dsimp only [t120010, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t157046_ok,t157047_ok,t157048_ok]
  decide +kernel
def t120009 : CertTree := (.dual 3 [(1,p 0x54f1ce61a2948)] [])
theorem t120009_ok : checkTreeNode 11 72 11 [1,5,8,9,0,2,0,0,4,3] [10] [] t120009 = true := by
  decide +kernel
def t81553 : CertTree := (.branch false t120058 [(2,t120059),(3,t120060),(4,t120061)])
theorem t81553_ok : checkTreeNode 11 72 10 [1,5,0,0,0,2,9,8,4,3] [] [] t81553 = true := by
  dsimp only [t81553, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t120058_ok,t120059_ok,t120060_ok,t120061_ok]
  decide +kernel
def t81552 : CertTree := (.branch false t120054 [(2,t120055),(3,t120056),(6,t120057)])
theorem t81552_ok : checkTreeNode 11 72 10 [1,5,0,0,9,2,0,8,4,3] [] [] t81552 = true := by
  dsimp only [t81552, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t120054_ok,t120055_ok,t120056_ok,t120057_ok]
  decide +kernel
def t81551 : CertTree := (.branch false t120050 [(2,t120051),(4,t120052),(6,t120053)])
theorem t81551_ok : checkTreeNode 11 72 10 [1,5,0,9,0,2,0,8,4,3] [] [] t81551 = true := by
  dsimp only [t81551, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t120050_ok,t120051_ok,t120052_ok,t120053_ok]
  decide +kernel
def t81550 : CertTree := (.conflictDup 0 3 7 10)
theorem t81550_ok : checkTreeNode 11 72 10 [1,5,9,0,0,2,0,8,4,3] [] [] t81550 = true := by
  decide +kernel
def t81549 : CertTree := (.dual 4 [(1,p 0x1e39cc34b1c318818c2),(1,p 0x3c739859218c6)] [])
theorem t81549_ok : checkTreeNode 11 72 10 [1,5,0,0,0,2,0,8,4,3] [9] [] t81549 = true := by
  decide +kernel
def t81548 : CertTree := (.advance 5 7 t120049)
theorem t81548_ok : checkTreeNode 11 72 10 [1,5,0,0,0,2,8,9,4,3] [] [] t81548 = true := by
  dsimp only [t81548, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t120049_ok]
  decide +kernel
def t81547 : CertTree := (.advance 5 7 t120048)
theorem t81547_ok : checkTreeNode 11 72 10 [1,5,0,0,9,2,8,0,4,3] [] [] t81547 = true := by
  dsimp only [t81547, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t120048_ok]
  decide +kernel
def t81546 : CertTree := (.advance 5 7 t120047)
theorem t81546_ok : checkTreeNode 11 72 10 [1,5,0,9,0,2,8,0,4,3] [] [] t81546 = true := by
  dsimp only [t81546, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t120047_ok]
  decide +kernel
def t81545 : CertTree := (.advance 5 7 t120046)
theorem t81545_ok : checkTreeNode 11 72 10 [1,5,9,0,0,2,8,0,4,3] [] [] t81545 = true := by
  dsimp only [t81545, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t120046_ok]
  decide +kernel
def t81544 : CertTree := (.dual 10 [(1,p 0x54a41c4a0c3cd24418820c2),(1,p 0x4a103491c318818c2),(1,p 0x59218c6),(2,p 0x162108)] [])
theorem t81544_ok : checkTreeNode 11 72 10 [1,5,0,0,0,2,8,0,4,3] [9] [] t81544 = true := by
  decide +kernel
def t81543 : CertTree := (.advance 4 6 t120045)
theorem t81543_ok : checkTreeNode 11 72 10 [1,5,0,0,8,2,0,9,4,3] [] [] t81543 = true := by
  dsimp only [t81543, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t120045_ok]
  decide +kernel
def t81542 : CertTree := (.advance 4 6 t120044)
theorem t81542_ok : checkTreeNode 11 72 10 [1,5,0,0,8,2,9,0,4,3] [] [] t81542 = true := by
  dsimp only [t81542, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t120044_ok]
  decide +kernel
def t81541 : CertTree := (.advance 4 6 t120043)
theorem t81541_ok : checkTreeNode 11 72 10 [1,5,0,9,8,2,0,0,4,3] [] [] t81541 = true := by
  dsimp only [t81541, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t120043_ok]
  decide +kernel
def t81540 : CertTree := (.advance 4 6 t120042)
theorem t81540_ok : checkTreeNode 11 72 10 [1,5,9,0,8,2,0,0,4,3] [] [] t81540 = true := by
  dsimp only [t81540, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t120042_ok]
  decide +kernel
def t81539 : CertTree := (.dual 10000 [(3333,p 0x2a78e730b1c318818c2),(3334,p 0x739c2108)] [])
theorem t81539_ok : checkTreeNode 11 72 10 [1,5,0,0,8,2,0,0,4,3] [9] [] t81539 = true := by
  decide +kernel
def t81538 : CertTree := (.branch false t120038 [(2,t120039),(4,t120040),(6,t120041)])
theorem t81538_ok : checkTreeNode 11 72 10 [1,5,0,8,0,2,0,9,4,3] [] [] t81538 = true := by
  dsimp only [t81538, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t120038_ok,t120039_ok,t120040_ok,t120041_ok]
  decide +kernel
def t81537 : CertTree := (.branch false t120034 [(2,t120035),(4,t120036),(7,t120037)])
theorem t81537_ok : checkTreeNode 11 72 10 [1,5,0,8,0,2,9,0,4,3] [] [] t81537 = true := by
  dsimp only [t81537, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t120034_ok,t120035_ok,t120036_ok,t120037_ok]
  decide +kernel
def t81536 : CertTree := (.branch false t120030 [(2,t120031),(6,t120032),(7,t120033)])
theorem t81536_ok : checkTreeNode 11 72 10 [1,5,0,8,9,2,0,0,4,3] [] [] t81536 = true := by
  dsimp only [t81536, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t120030_ok,t120031_ok,t120032_ok,t120033_ok]
  decide +kernel
def t81535 : CertTree := (.branch false t120026 [(4,t120027),(6,t120028),(7,t120029)])
theorem t81535_ok : checkTreeNode 11 72 10 [1,5,9,8,0,2,0,0,4,3] [] [] t81535 = true := by
  dsimp only [t81535, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t120026_ok,t120027_ok,t120028_ok,t120029_ok]
  decide +kernel
def t81534 : CertTree := (.branch false t120021 [(2,t120022),(4,t120023),(6,t120024),(7,t120025)])
theorem t81534_ok : checkTreeNode 11 72 10 [1,5,0,8,0,2,0,0,4,3] [9] [] t81534 = true := by
  dsimp only [t81534, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t120021_ok,t120022_ok,t120023_ok,t120024_ok,t120025_ok]
  decide +kernel
def t81533 : CertTree := (.conflictDup 1 3 7 9)
theorem t81533_ok : checkTreeNode 11 72 10 [1,5,8,0,0,2,0,9,4,3] [] [] t81533 = true := by
  decide +kernel
def t81532 : CertTree := (.branch false t120017 [(3,t120018),(4,t120019),(7,t120020)])
theorem t81532_ok : checkTreeNode 11 72 10 [1,5,8,0,0,2,9,0,4,3] [] [] t81532 = true := by
  dsimp only [t81532, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t120017_ok,t120018_ok,t120019_ok,t120020_ok]
  decide +kernel
def t81531 : CertTree := (.branch false t120013 [(3,t120014),(6,t120015),(7,t120016)])
theorem t81531_ok : checkTreeNode 11 72 10 [1,5,8,0,9,2,0,0,4,3] [] [] t81531 = true := by
  dsimp only [t81531, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t120013_ok,t120014_ok,t120015_ok,t120016_ok]
  decide +kernel
def t81530 : CertTree := (.branch false t120009 [(4,t120010),(6,t120011),(7,t120012)])
theorem t81530_ok : checkTreeNode 11 72 10 [1,5,8,9,0,2,0,0,4,3] [] [] t81530 = true := by
  dsimp only [t81530, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t120009_ok,t120010_ok,t120011_ok,t120012_ok]
  decide +kernel
def t81529 : CertTree := (.dual 2 [(1,p 0x133c73986922106)] [])
theorem t81529_ok : checkTreeNode 11 72 10 [1,5,8,0,0,2,0,0,4,3] [9] [] t81529 = true := by
  decide +kernel
def t47705 : CertTree := (.branch false t81549 [(2,t81550),(3,t81551),(4,t81552),(6,t81553)])
theorem t47705_ok : checkTreeNode 11 72 9 [1,5,0,0,0,2,0,8,4,3] [] [] t47705 = true := by
  dsimp only [t47705, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t81549_ok,t81550_ok,t81551_ok,t81552_ok,t81553_ok]
  decide +kernel
def t47704 : CertTree := (.branch false t81544 [(2,t81545),(3,t81546),(4,t81547),(7,t81548)])
theorem t47704_ok : checkTreeNode 11 72 9 [1,5,0,0,0,2,8,0,4,3] [] [] t47704 = true := by
  dsimp only [t47704, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t81544_ok,t81545_ok,t81546_ok,t81547_ok,t81548_ok]
  decide +kernel
def t47703 : CertTree := (.branch false t81539 [(2,t81540),(3,t81541),(6,t81542),(7,t81543)])
theorem t47703_ok : checkTreeNode 11 72 9 [1,5,0,0,8,2,0,0,4,3] [] [] t47703 = true := by
  dsimp only [t47703, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t81539_ok,t81540_ok,t81541_ok,t81542_ok,t81543_ok]
  decide +kernel
def t47702 : CertTree := (.branch false t81534 [(2,t81535),(4,t81536),(6,t81537),(7,t81538)])
theorem t47702_ok : checkTreeNode 11 72 9 [1,5,0,8,0,2,0,0,4,3] [] [] t47702 = true := by
  dsimp only [t47702, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t81534_ok,t81535_ok,t81536_ok,t81537_ok,t81538_ok]
  decide +kernel
def t47701 : CertTree := (.branch false t81529 [(3,t81530),(4,t81531),(6,t81532),(7,t81533)])
theorem t47701_ok : checkTreeNode 11 72 9 [1,5,8,0,0,2,0,0,4,3] [] [] t47701 = true := by
  dsimp only [t47701, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t81529_ok,t81530_ok,t81531_ok,t81532_ok,t81533_ok]
  decide +kernel
def t47700 : CertTree := (.dual 10002 [(286,p 0xaaa51cc3cd24418820c2),(1143,p 0xa9e39cc34b1c318818c2),(1142,p 0x99e39cc3491c318818c2),(286,p 0x133c739869218c6),(1143,p 0x113c739869218c6)] [])
theorem t47700_ok : checkTreeNode 11 72 9 [1,5,0,0,0,2,0,0,4,3] [8] [] t47700 = true := by
  decide +kernel
def t23997 : CertTree := (.branch false t47700 [(2,t47701),(3,t47702),(4,t47703),(6,t47704),(7,t47705)])
theorem t23997_ok : checkTreeNode 11 72 8 [1,5,0,0,0,2,0,0,4,3] [] [] t23997 = true := by
  dsimp only [t23997, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t47700_ok,t47701_ok,t47702_ok,t47703_ok,t47704_ok,t47705_ok]
  decide +kernel
def t9449 : CertTree := (.advance 8 10 t23997)
theorem t9449_ok : checkTreeNode 11 72 7 [1,5,0,0,0,2,0,0,4,3] [] [] t9449 = true := by
  dsimp only [t9449, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t23997_ok]
  decide +kernel
def t2893 : CertTree := (.advance 0 2 t9449)
theorem t2893_ok : checkTreeNode 11 72 6 [1,5,0,0,0,2,0,0,4,3] [] [] t2893 = true := by
  dsimp only [t2893, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t9449_ok]
  decide +kernel
end Pure11L72
