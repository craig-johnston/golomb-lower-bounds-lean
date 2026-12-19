import Pure11L72C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000

namespace Pure11L72
open LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge
open LeapsInBounds.Golomb
def t153339 : CertTree := (.conflictDup 4 6 8 10)
theorem t153339_ok : checkTreeNode 11 72 12 [1,4,0,2,11,3,7,9,8,6] [] [] t153339 = true := by
  decide +kernel
def t153338 : CertTree := (.conflictDup 1 4 7 9)
theorem t153338_ok : checkTreeNode 11 72 12 [1,4,11,2,0,3,7,9,8,6] [] [] t153338 = true := by
  decide +kernel
def t153337 : CertTree := (.dual 30 [(1,p 0x22394834518828c2),(2,p 0x1e31482c418820c2),(2,p 0x1a29481c318818c2),(1,p 0x294a)] [])
theorem t153337_ok : checkTreeNode 11 72 12 [1,4,0,2,0,3,7,9,8,6] [11] [] t153337 = true := by
  decide +kernel
def t115483 : CertTree := (.conflictDup 4 6 8 10)
theorem t115483_ok : checkTreeNode 11 72 11 [1,4,0,2,10,3,9,8,7,6] [] [] t115483 = true := by
  decide +kernel
def t115482 : CertTree := (.conflictDup 0 3 7 9)
theorem t115482_ok : checkTreeNode 11 72 11 [1,4,10,2,0,3,9,8,7,6] [] [] t115482 = true := by
  decide +kernel
def t115481 : CertTree := (.dual 30 [(1,p 0x22394834518828c2),(2,p 0x1e31482c418820c2),(2,p 0x1a29481c318818c2),(1,p 0x294a)] [])
theorem t115481_ok : checkTreeNode 11 72 11 [1,4,0,2,0,3,9,8,7,6] [10] [] t115481 = true := by
  decide +kernel
def t115480 : CertTree := (.conflictDup 5 7 8 10)
theorem t115480_ok : checkTreeNode 11 72 11 [1,4,0,2,9,3,10,8,7,6] [] [] t115480 = true := by
  decide +kernel
def t115479 : CertTree := (.conflictDup 2 5 7 10)
theorem t115479_ok : checkTreeNode 11 72 11 [1,4,10,2,9,3,0,8,7,6] [] [] t115479 = true := by
  decide +kernel
def t115478 : CertTree := (.dual 30 [(1,p 0xa94730839439c834518828c2),(2,p 0x54839839ca2c418820c2),(2,p 0x1e39cc1c318818c2),(1,p 0x39ce)] [])
theorem t115478_ok : checkTreeNode 11 72 11 [1,4,0,2,9,3,0,8,7,6] [10] [] t115478 = true := by
  decide +kernel
def t115477 : CertTree := (.conflictDup 4 6 8 10)
theorem t115477_ok : checkTreeNode 11 72 11 [1,4,0,2,10,3,8,9,7,6] [] [] t115477 = true := by
  decide +kernel
def t115476 : CertTree := (.conflictDup 1 4 7 9)
theorem t115476_ok : checkTreeNode 11 72 11 [1,4,10,2,0,3,8,9,7,6] [] [] t115476 = true := by
  decide +kernel
def t115475 : CertTree := (.dual 30 [(1,p 0x22394834518828c2),(2,p 0x1e31482c418820c2),(2,p 0x1a29481c318818c2),(1,p 0x294a)] [])
theorem t115475_ok : checkTreeNode 11 72 11 [1,4,0,2,0,3,8,9,7,6] [10] [] t115475 = true := by
  decide +kernel
def t115474 : CertTree := (.conflictDup 3 6 7 9)
theorem t115474_ok : checkTreeNode 11 72 11 [1,4,0,2,10,3,9,7,8,6] [] [] t115474 = true := by
  decide +kernel
def t115473 : CertTree := (.conflictDup 1 3 8 10)
theorem t115473_ok : checkTreeNode 11 72 11 [1,4,10,2,0,3,9,7,8,6] [] [] t115473 = true := by
  decide +kernel
def t115472 : CertTree := (.dual 30 [(1,p 0x22394834518828c2),(2,p 0x1e31482c418820c2),(2,p 0x1a29481c318818c2),(1,p 0x294a)] [])
theorem t115472_ok : checkTreeNode 11 72 11 [1,4,0,2,0,3,9,7,8,6] [10] [] t115472 = true := by
  decide +kernel
def t115471 : CertTree := (.branch false t153337 [(2,t153338),(4,t153339)])
theorem t115471_ok : checkTreeNode 11 72 11 [1,4,0,2,0,3,7,9,8,6] [] [] t115471 = true := by
  dsimp only [t115471, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t153337_ok,t153338_ok,t153339_ok]
  decide +kernel
def t115470 : CertTree := (.conflictDup 4 6 8 10)
theorem t115470_ok : checkTreeNode 11 72 11 [1,4,0,2,10,3,9,8,6,7] [] [] t115470 = true := by
  decide +kernel
def t115469 : CertTree := (.conflictDup 1 3 7 9)
theorem t115469_ok : checkTreeNode 11 72 11 [1,4,10,2,0,3,9,8,6,7] [] [] t115469 = true := by
  decide +kernel
def t115468 : CertTree := (.dual 30 [(1,p 0x22394834518828c2),(2,p 0x1e31482c418820c2),(2,p 0x1a29481c318818c2),(1,p 0x294a)] [])
theorem t115468_ok : checkTreeNode 11 72 11 [1,4,0,2,0,3,9,8,6,7] [10] [] t115468 = true := by
  decide +kernel
def t115467 : CertTree := (.conflictDup 4 6 8 10)
theorem t115467_ok : checkTreeNode 11 72 11 [1,4,0,2,10,3,8,9,6,7] [] [] t115467 = true := by
  decide +kernel
def t115466 : CertTree := (.conflictDup 0 3 7 9)
theorem t115466_ok : checkTreeNode 11 72 11 [1,4,10,2,0,3,8,9,6,7] [] [] t115466 = true := by
  decide +kernel
def t115465 : CertTree := (.dual 30 [(1,p 0x22394834518828c2),(2,p 0x1e31482c418820c2),(2,p 0x1a29481c318818c2),(1,p 0x294a)] [])
theorem t115465_ok : checkTreeNode 11 72 11 [1,4,0,2,0,3,8,9,6,7] [10] [] t115465 = true := by
  decide +kernel
def t115464 : CertTree := (.dual 6 [(1,p 0x1e394824418820c2)] [])
theorem t115464_ok : checkTreeNode 11 72 11 [1,4,0,2,0,3,6,10,8,7] [] [] t115464 = true := by
  decide +kernel
def t115463 : CertTree := (.conflictDup 3 6 8 10)
theorem t115463_ok : checkTreeNode 11 72 11 [1,4,0,2,10,3,6,0,8,7] [] [] t115463 = true := by
  decide +kernel
def t115462 : CertTree := (.conflictDup 0 3 8 10)
theorem t115462_ok : checkTreeNode 11 72 11 [1,4,10,2,0,3,6,0,8,7] [] [] t115462 = true := by
  decide +kernel
def t115461 : CertTree := (.dual 30 [(1,p 0x2a520e290622394834518828c2),(2,p 0x2a520e21061e31482c418820c2),(2,p 0x29081a29481c318818c2),(1,p 0x294a)] [])
theorem t115461_ok : checkTreeNode 11 72 11 [1,4,0,2,0,3,6,0,8,7] [10] [] t115461 = true := by
  decide +kernel
def t76952 : CertTree := (.dual 6 [(1,p 0x1a314818a3122082)] [])
theorem t76952_ok : checkTreeNode 11 72 10 [1,0,4,2,0,3,8,9,7,5] [] [] t76952 = true := by
  decide +kernel
def t76951 : CertTree := (.conflictDup 4 6 8 10)
theorem t76951_ok : checkTreeNode 11 72 10 [1,0,4,2,9,3,8,0,7,5] [] [] t76951 = true := by
  decide +kernel
def t76950 : CertTree := (.dual 5 [(1,p 0x132107162948),(1,p 0x2108162948),(1,p 0x8420294a)] [])
theorem t76950_ok : checkTreeNode 11 72 10 [1,9,4,2,0,3,8,0,7,5] [] [] t76950 = true := by
  decide +kernel
def t76949 : CertTree := (.dual 30 [(1,p 0x2a520e290622394818a3162882),(2,p 0x2a520e21061e314814a3122082),(2,p 0x14840d14a40e1882),(1,p 0x14a50a1082)] [])
theorem t76949_ok : checkTreeNode 11 72 10 [1,0,4,2,0,3,8,0,7,5] [9] [] t76949 = true := by
  decide +kernel
def t76948 : CertTree := (.dual 6 [(1,p 0x1a314818a3122082)] [])
theorem t76948_ok : checkTreeNode 11 72 10 [1,0,4,2,0,3,7,9,8,5] [] [] t76948 = true := by
  decide +kernel
def t76947 : CertTree := (.dual 30 [(1,p 0x54a41c520c2105162882),(2,p 0x2a520e2106122082),(2,p 0x29080e1882),(1,p 0xa1082)] [])
theorem t76947_ok : checkTreeNode 11 72 10 [1,0,4,2,9,3,7,0,8,5] [] [] t76947 = true := by
  decide +kernel
def t76946 : CertTree := (.conflictDup 1 3 8 10)
theorem t76946_ok : checkTreeNode 11 72 10 [1,9,4,2,0,3,7,0,8,5] [] [] t76946 = true := by
  decide +kernel
def t76945 : CertTree := (.dual 30 [(1,p 0x2a520e290622394818a3162882),(2,p 0x2a520e21061e314814a3122082),(2,p 0x14840d14a40e1882),(1,p 0x14a50a1082)] [])
theorem t76945_ok : checkTreeNode 11 72 10 [1,0,4,2,0,3,7,0,8,5] [9] [] t76945 = true := by
  decide +kernel
def t76944 : CertTree := (.branch false t115481 [(2,t115482),(4,t115483)])
theorem t76944_ok : checkTreeNode 11 72 10 [1,4,0,2,0,3,9,8,7,6] [] [] t76944 = true := by
  dsimp only [t76944, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t115481_ok,t115482_ok,t115483_ok]
  decide +kernel
def t76943 : CertTree := (.branch false t115478 [(2,t115479),(6,t115480)])
theorem t76943_ok : checkTreeNode 11 72 10 [1,4,0,2,9,3,0,8,7,6] [] [] t76943 = true := by
  dsimp only [t76943, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t115478_ok,t115479_ok,t115480_ok]
  decide +kernel
def t76942 : CertTree := (.conflictDup 1 3 8 10)
theorem t76942_ok : checkTreeNode 11 72 10 [1,4,9,2,0,3,0,8,7,6] [] [] t76942 = true := by
  decide +kernel
def t76941 : CertTree := (.dual 30 [(1,p 0x1528e622394834518828c2),(2,p 0x1520e61e31482c418820c2),(2,p 0xf1ce61a29481c318818c2),(1,p 0x739c294a)] [])
theorem t76941_ok : checkTreeNode 11 72 10 [1,4,0,2,0,3,0,8,7,6] [9] [] t76941 = true := by
  decide +kernel
def t76940 : CertTree := (.branch false t115475 [(2,t115476),(4,t115477)])
theorem t76940_ok : checkTreeNode 11 72 10 [1,4,0,2,0,3,8,9,7,6] [] [] t76940 = true := by
  dsimp only [t76940, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t115475_ok,t115476_ok,t115477_ok]
  decide +kernel
def t76939 : CertTree := (.conflictDup 3 5 5 7)
theorem t76939_ok : checkTreeNode 11 72 10 [1,4,0,2,9,3,8,0,7,6] [] [] t76939 = true := by
  decide +kernel
def t76938 : CertTree := (.conflictDup 1 3 8 10)
theorem t76938_ok : checkTreeNode 11 72 10 [1,4,9,2,0,3,8,0,7,6] [] [] t76938 = true := by
  decide +kernel
def t76937 : CertTree := (.dual 10002 [(1667,p 0x2a4a0e21061e314824418820c2),(1666,p 0x294a)] [])
theorem t76937_ok : checkTreeNode 11 72 10 [1,4,0,2,0,3,8,0,7,6] [9] [] t76937 = true := by
  decide +kernel
def t76936 : CertTree := (.branch false t115472 [(2,t115473),(4,t115474)])
theorem t76936_ok : checkTreeNode 11 72 10 [1,4,0,2,0,3,9,7,8,6] [] [] t76936 = true := by
  dsimp only [t76936, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t115472_ok,t115473_ok,t115474_ok]
  decide +kernel
def t76935 : CertTree := (.conflictDup 3 6 8 10)
theorem t76935_ok : checkTreeNode 11 72 10 [1,4,0,2,9,3,0,7,8,6] [] [] t76935 = true := by
  decide +kernel
def t76934 : CertTree := (.conflictDup 0 3 8 10)
theorem t76934_ok : checkTreeNode 11 72 10 [1,4,9,2,0,3,0,7,8,6] [] [] t76934 = true := by
  decide +kernel
def t76933 : CertTree := (.dual 30 [(1,p 0x1528e622394834518828c2),(2,p 0x1520e61e31482c418820c2),(2,p 0xf1ce61a29481c318818c2),(1,p 0x739c294a)] [])
theorem t76933_ok : checkTreeNode 11 72 10 [1,4,0,2,0,3,0,7,8,6] [9] [] t76933 = true := by
  decide +kernel
def t76932 : CertTree := (.conflictDup 6 8 8 10)
theorem t76932_ok : checkTreeNode 11 72 10 [1,4,0,2,0,3,8,7,9,6] [] [] t76932 = true := by
  decide +kernel
def t76931 : CertTree := (.conflictDup 3 5 5 7)
theorem t76931_ok : checkTreeNode 11 72 10 [1,4,0,2,9,3,8,7,0,6] [] [] t76931 = true := by
  decide +kernel
def t76930 : CertTree := (.conflictDup 1 4 6 8)
theorem t76930_ok : checkTreeNode 11 72 10 [1,4,9,2,0,3,8,7,0,6] [] [] t76930 = true := by
  decide +kernel
def t76929 : CertTree := (.dual 30 [(1,p 0x54a4a0524e292622394834518828c2),(2,p 0x2a525029271e31482c418820c2),(2,p 0x1529281a29481c318818c2),(1,p 0xa4a4294a)] [])
theorem t76929_ok : checkTreeNode 11 72 10 [1,4,0,2,0,3,8,7,0,6] [9] [] t76929 = true := by
  decide +kernel
def t76928 : CertTree := (.advance 5 7 t115471)
theorem t76928_ok : checkTreeNode 11 72 10 [1,4,0,2,0,3,7,9,8,6] [] [] t76928 = true := by
  dsimp only [t76928, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t115471_ok]
  decide +kernel
def t76927 : CertTree := (.conflictDup 3 6 8 10)
theorem t76927_ok : checkTreeNode 11 72 10 [1,4,0,2,9,3,7,0,8,6] [] [] t76927 = true := by
  decide +kernel
def t76926 : CertTree := (.conflictDup 0 3 8 10)
theorem t76926_ok : checkTreeNode 11 72 10 [1,4,9,2,0,3,7,0,8,6] [] [] t76926 = true := by
  decide +kernel
def t76925 : CertTree := (.dual 30 [(1,p 0x2a520e290622394834518828c2),(2,p 0x2a520e21061e31482c418820c2),(2,p 0x29081a29481c318818c2),(1,p 0x294a)] [])
theorem t76925_ok : checkTreeNode 11 72 10 [1,4,0,2,0,3,7,0,8,6] [9] [] t76925 = true := by
  decide +kernel
def t76924 : CertTree := (.conflictDup 6 8 8 10)
theorem t76924_ok : checkTreeNode 11 72 10 [1,4,0,2,0,3,7,8,9,6] [] [] t76924 = true := by
  decide +kernel
def t76923 : CertTree := (.dual 30 [(1,p 0xa94940a49c524c34518828c2),(2,p 0x54a4a0524e2c418820c2),(2,p 0x2a52501c318818c2),(1,p 0x5252)] [])
theorem t76923_ok : checkTreeNode 11 72 10 [1,4,0,2,9,3,7,8,0,6] [] [] t76923 = true := by
  decide +kernel
def t76922 : CertTree := (.conflictDup 1 4 6 8)
theorem t76922_ok : checkTreeNode 11 72 10 [1,4,9,2,0,3,7,8,0,6] [] [] t76922 = true := by
  decide +kernel
def t76921 : CertTree := (.dual 30 [(1,p 0x54a4a0524e292622394834518828c2),(2,p 0x2a525029271e31482c418820c2),(2,p 0x1529281a29481c318818c2),(1,p 0xa4a4294a)] [])
theorem t76921_ok : checkTreeNode 11 72 10 [1,4,0,2,0,3,7,8,0,6] [9] [] t76921 = true := by
  decide +kernel
def t76920 : CertTree := (.branch false t115468 [(2,t115469),(4,t115470)])
theorem t76920_ok : checkTreeNode 11 72 10 [1,4,0,2,0,3,9,8,6,7] [] [] t76920 = true := by
  dsimp only [t76920, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t115468_ok,t115469_ok,t115470_ok]
  decide +kernel
def t76919 : CertTree := (.conflictDup 3 6 7 9)
theorem t76919_ok : checkTreeNode 11 72 10 [1,4,0,2,9,3,0,8,6,7] [] [] t76919 = true := by
  decide +kernel
def t76918 : CertTree := (.conflictDup 1 3 8 10)
theorem t76918_ok : checkTreeNode 11 72 10 [1,4,9,2,0,3,0,8,6,7] [] [] t76918 = true := by
  decide +kernel
def t76917 : CertTree := (.dual 30 [(1,p 0x1528e622394834518828c2),(2,p 0x1520e61e31482c418820c2),(2,p 0xf1ce61a29481c318818c2),(1,p 0x739c294a)] [])
theorem t76917_ok : checkTreeNode 11 72 10 [1,4,0,2,0,3,0,8,6,7] [9] [] t76917 = true := by
  decide +kernel
def t76916 : CertTree := (.branch false t115465 [(2,t115466),(4,t115467)])
theorem t76916_ok : checkTreeNode 11 72 10 [1,4,0,2,0,3,8,9,6,7] [] [] t76916 = true := by
  dsimp only [t76916, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t115465_ok,t115466_ok,t115467_ok]
  decide +kernel
def t76915 : CertTree := (.conflictDup 3 5 5 7)
theorem t76915_ok : checkTreeNode 11 72 10 [1,4,0,2,9,3,8,0,6,7] [] [] t76915 = true := by
  decide +kernel
def t76914 : CertTree := (.conflictDup 1 3 8 10)
theorem t76914_ok : checkTreeNode 11 72 10 [1,4,9,2,0,3,8,0,6,7] [] [] t76914 = true := by
  decide +kernel
def t76913 : CertTree := (.dual 30 [(1,p 0x2a520e290622394834518828c2),(2,p 0x2a520e21061e31482c418820c2),(2,p 0x29081a29481c318818c2),(1,p 0x294a)] [])
theorem t76913_ok : checkTreeNode 11 72 10 [1,4,0,2,0,3,8,0,6,7] [9] [] t76913 = true := by
  decide +kernel
def t76912 : CertTree := (.dual 10002 [(833,p 0x22394824418820c2),(834,p 0x1e314824418820c2)] [])
theorem t76912_ok : checkTreeNode 11 72 10 [1,4,0,2,0,3,9,7,6,8] [] [] t76912 = true := by
  decide +kernel
def t76911 : CertTree := (.conflictDup 3 6 8 10)
theorem t76911_ok : checkTreeNode 11 72 10 [1,4,0,2,9,3,0,7,6,8] [] [] t76911 = true := by
  decide +kernel
def t76910 : CertTree := (.conflictDup 0 3 8 10)
theorem t76910_ok : checkTreeNode 11 72 10 [1,4,9,2,0,3,0,7,6,8] [] [] t76910 = true := by
  decide +kernel
def t76909 : CertTree := (.dual 30 [(1,p 0x1528e622394834518828c2),(2,p 0x1520e61e31482c418820c2),(2,p 0xf1ce61a29481c318818c2),(1,p 0x739c294a)] [])
theorem t76909_ok : checkTreeNode 11 72 10 [1,4,0,2,0,3,0,7,6,8] [9] [] t76909 = true := by
  decide +kernel
def t76908 : CertTree := (.conflictDup 6 8 8 10)
theorem t76908_ok : checkTreeNode 11 72 10 [1,4,0,2,0,3,9,6,8,7] [] [] t76908 = true := by
  decide +kernel
def t76907 : CertTree := (.conflictDup 3 6 7 9)
theorem t76907_ok : checkTreeNode 11 72 10 [1,4,0,2,9,3,0,6,8,7] [] [] t76907 = true := by
  decide +kernel
def t76906 : CertTree := (.conflictDup 1 4 8 10)
theorem t76906_ok : checkTreeNode 11 72 10 [1,4,9,2,0,3,0,6,8,7] [] [] t76906 = true := by
  decide +kernel
def t76905 : CertTree := (.dual 30 [(1,p 0x1528e622394834518828c2),(2,p 0x1520e61e31482c418820c2),(2,p 0xf1ce61a29481c318818c2),(1,p 0x739c294a)] [])
theorem t76905_ok : checkTreeNode 11 72 10 [1,4,0,2,0,3,0,6,8,7] [9] [] t76905 = true := by
  decide +kernel
def t76904 : CertTree := (.conflictDup 6 8 8 10)
theorem t76904_ok : checkTreeNode 11 72 10 [1,4,0,2,0,3,9,6,7,8] [] [] t76904 = true := by
  decide +kernel
def t76903 : CertTree := (.dual 9996 [(694,p 0xa94730939441c834618830c2),(139,p 0x990730739439c834618830c2)] [])
theorem t76903_ok : checkTreeNode 11 72 10 [1,4,0,2,9,3,0,6,7,8] [] [] t76903 = true := by
  decide +kernel
def t76902 : CertTree := (.conflictDup 1 4 8 10)
theorem t76902_ok : checkTreeNode 11 72 10 [1,4,9,2,0,3,0,6,7,8] [] [] t76902 = true := by
  decide +kernel
def t76901 : CertTree := (.dual 30 [(1,p 0x1528e622394834518828c2),(2,p 0x1520e61e31482c418820c2),(2,p 0xf1ce61a29481c318818c2),(1,p 0x739c294a)] [])
theorem t76901_ok : checkTreeNode 11 72 10 [1,4,0,2,0,3,0,6,7,8] [9] [] t76901 = true := by
  decide +kernel
def t76900 : CertTree := (.branch false t115461 [(2,t115462),(4,t115463),(7,t115464)])
theorem t76900_ok : checkTreeNode 11 72 10 [1,4,0,2,0,3,6,0,8,7] [] [] t76900 = true := by
  dsimp only [t76900, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t115461_ok,t115462_ok,t115463_ok,t115464_ok]
  decide +kernel
def t43836 : CertTree := (.dual 6 [(1,p 0x1520e61a314818a3122082)] [])
theorem t43836_ok : checkTreeNode 11 72 9 [1,0,4,2,0,3,0,8,7,5] [] [] t43836 = true := by
  decide +kernel
def t43835 : CertTree := (.branch false t76949 [(1,t76950),(4,t76951),(7,t76952)])
theorem t43835_ok : checkTreeNode 11 72 9 [1,0,4,2,0,3,8,0,7,5] [] [] t43835 = true := by
  dsimp only [t43835, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t76949_ok,t76950_ok,t76951_ok,t76952_ok]
  decide +kernel
def t43834 : CertTree := (.dual 30 [(1,p 0x1554a39841ca1ce4162882),(2,p 0xaaa41cc1ce5122082),(2,p 0x54f1ce60e1882),(1,p 0x1ce70a1082)] [])
theorem t43834_ok : checkTreeNode 11 72 9 [1,0,4,2,8,3,0,0,7,5] [] [] t43834 = true := by
  decide +kernel
def t43833 : CertTree := (.conflictDup 1 3 8 10)
theorem t43833_ok : checkTreeNode 11 72 9 [1,8,4,2,0,3,0,0,7,5] [] [] t43833 = true := by
  decide +kernel
def t43832 : CertTree := (.dual 30 [(1,p 0x55528e622394818a3162882),(2,p 0x55520e61e314814a3122082),(2,p 0x2a78e730d14a40e1882),(1,p 0x39ce14a50a1082)] [])
theorem t43832_ok : checkTreeNode 11 72 9 [1,0,4,2,0,3,0,0,7,5] [8] [] t43832 = true := by
  decide +kernel
def t43831 : CertTree := (.branch false t76945 [(1,t76946),(4,t76947),(7,t76948)])
theorem t43831_ok : checkTreeNode 11 72 9 [1,0,4,2,0,3,7,0,8,5] [] [] t43831 = true := by
  dsimp only [t43831, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t76945_ok,t76946_ok,t76947_ok,t76948_ok]
  decide +kernel
def t43830 : CertTree := (.dual 10002 [(1167,p 0x54a4a0524e25261e314818a3122082),(166,p 0x2a525025271e314818a3122082),(334,p 0x2a4a5018a5122082)] [])
theorem t43830_ok : checkTreeNode 11 72 9 [1,0,4,2,0,3,7,8,0,5] [] [] t43830 = true := by
  decide +kernel
def t43829 : CertTree := (.conflictDup 3 5 5 7)
theorem t43829_ok : checkTreeNode 11 72 9 [1,0,4,2,8,3,7,0,0,5] [] [] t43829 = true := by
  decide +kernel
def t43828 : CertTree := (.dual 2 [(1,p 0x1544841c314a)] [])
theorem t43828_ok : checkTreeNode 11 72 9 [1,8,4,2,0,3,7,0,0,5] [] [] t43828 = true := by
  decide +kernel
def t43827 : CertTree := (.dual 30 [(1,p 0xaaa520e290622394818a3162882),(2,p 0xaaa520e21061e314814a3122082),(2,p 0xa94840d14a40e1882),(1,p 0x525214a50a1082)] [])
theorem t43827_ok : checkTreeNode 11 72 9 [1,0,4,2,0,3,7,0,0,5] [8] [] t43827 = true := by
  decide +kernel
def t43826 : CertTree := (.branch false t76941 [(2,t76942),(4,t76943),(6,t76944)])
theorem t43826_ok : checkTreeNode 11 72 9 [1,4,0,2,0,3,0,8,7,6] [] [] t43826 = true := by
  dsimp only [t43826, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t76941_ok,t76942_ok,t76943_ok,t76944_ok]
  decide +kernel
def t43825 : CertTree := (.branch false t76937 [(2,t76938),(4,t76939),(7,t76940)])
theorem t43825_ok : checkTreeNode 11 72 9 [1,4,0,2,0,3,8,0,7,6] [] [] t43825 = true := by
  dsimp only [t43825, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t76937_ok,t76938_ok,t76939_ok,t76940_ok]
  decide +kernel
def t43824 : CertTree := (.conflictDup 3 6 8 10)
theorem t43824_ok : checkTreeNode 11 72 9 [1,4,0,2,8,3,0,0,7,6] [] [] t43824 = true := by
  decide +kernel
def t43823 : CertTree := (.conflictDup 0 3 8 10)
theorem t43823_ok : checkTreeNode 11 72 9 [1,4,8,2,0,3,0,0,7,6] [] [] t43823 = true := by
  decide +kernel
def t43822 : CertTree := (.dual 30 [(1,p 0x55528e622394834518828c2),(2,p 0x55520e61e31482c418820c2),(2,p 0x54f1ce61a29481c318818c2),(1,p 0x739c294a)] [])
theorem t43822_ok : checkTreeNode 11 72 9 [1,4,0,2,0,3,0,0,7,6] [8] [] t43822 = true := by
  decide +kernel
def t43821 : CertTree := (.branch false t76933 [(2,t76934),(4,t76935),(6,t76936)])
theorem t43821_ok : checkTreeNode 11 72 9 [1,4,0,2,0,3,0,7,8,6] [] [] t43821 = true := by
  dsimp only [t43821, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t76933_ok,t76934_ok,t76935_ok,t76936_ok]
  decide +kernel
def t43820 : CertTree := (.branch false t76929 [(2,t76930),(4,t76931),(8,t76932)])
theorem t43820_ok : checkTreeNode 11 72 9 [1,4,0,2,0,3,8,7,0,6] [] [] t43820 = true := by
  dsimp only [t43820, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t76929_ok,t76930_ok,t76931_ok,t76932_ok]
  decide +kernel
def t43819 : CertTree := (.dual 12 [(1,p 0x54a4a0a94730839441c834618830c2)] [])
theorem t43819_ok : checkTreeNode 11 72 9 [1,4,0,2,8,3,0,7,0,6] [] [] t43819 = true := by
  decide +kernel
def t43818 : CertTree := (.dual 4 [(1,p 0xa94941120e61a3148)] [])
theorem t43818_ok : checkTreeNode 11 72 9 [1,4,8,2,0,3,0,7,0,6] [] [] t43818 = true := by
  decide +kernel
def t43817 : CertTree := (.dual 30 [(1,p 0xa94941528e622394834518828c2),(2,p 0xa94941520e61e31482c418820c2),(2,p 0xa94940f1ce61a29481c318818c2),(1,p 0x14948739c294a)] [])
theorem t43817_ok : checkTreeNode 11 72 9 [1,4,0,2,0,3,0,7,0,6] [8] [] t43817 = true := by
  decide +kernel
def t43816 : CertTree := (.branch false t76925 [(2,t76926),(4,t76927),(7,t76928)])
theorem t43816_ok : checkTreeNode 11 72 9 [1,4,0,2,0,3,7,0,8,6] [] [] t43816 = true := by
  dsimp only [t43816, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t76925_ok,t76926_ok,t76927_ok,t76928_ok]
  decide +kernel
def t43815 : CertTree := (.branch false t76921 [(2,t76922),(4,t76923),(8,t76924)])
theorem t43815_ok : checkTreeNode 11 72 9 [1,4,0,2,0,3,7,8,0,6] [] [] t43815 = true := by
  dsimp only [t43815, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t76921_ok,t76922_ok,t76923_ok,t76924_ok]
  decide +kernel
def t43814 : CertTree := (.conflictDup 3 5 5 7)
theorem t43814_ok : checkTreeNode 11 72 9 [1,4,0,2,8,3,7,0,0,6] [] [] t43814 = true := by
  decide +kernel
def t43813 : CertTree := (.conflictDup 2 4 5 7)
theorem t43813_ok : checkTreeNode 11 72 9 [1,4,8,2,0,3,7,0,0,6] [] [] t43813 = true := by
  decide +kernel
def t43812 : CertTree := (.dual 30 [(1,p 0xaaa520e290622394834518828c2),(2,p 0xaaa520e21061e31482c418820c2),(2,p 0x1529081a29481c318818c2),(1,p 0xa4a4294a)] [])
theorem t43812_ok : checkTreeNode 11 72 9 [1,4,0,2,0,3,7,0,0,6] [8] [] t43812 = true := by
  decide +kernel
def t43811 : CertTree := (.branch false t76917 [(2,t76918),(4,t76919),(6,t76920)])
theorem t43811_ok : checkTreeNode 11 72 9 [1,4,0,2,0,3,0,8,6,7] [] [] t43811 = true := by
  dsimp only [t43811, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t76917_ok,t76918_ok,t76919_ok,t76920_ok]
  decide +kernel
def t43810 : CertTree := (.branch false t76913 [(2,t76914),(4,t76915),(7,t76916)])
theorem t43810_ok : checkTreeNode 11 72 9 [1,4,0,2,0,3,8,0,6,7] [] [] t43810 = true := by
  dsimp only [t43810, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t76913_ok,t76914_ok,t76915_ok,t76916_ok]
  decide +kernel
def t43809 : CertTree := (.conflictDup 3 6 8 10)
theorem t43809_ok : checkTreeNode 11 72 9 [1,4,0,2,8,3,0,0,6,7] [] [] t43809 = true := by
  decide +kernel
def t43808 : CertTree := (.conflictDup 0 3 8 10)
theorem t43808_ok : checkTreeNode 11 72 9 [1,4,8,2,0,3,0,0,6,7] [] [] t43808 = true := by
  decide +kernel
def t43807 : CertTree := (.dual 30 [(1,p 0x55528e622394834518828c2),(2,p 0x55520e61e31482c418820c2),(2,p 0x54f1ce61a29481c318818c2),(1,p 0x739c294a)] [])
theorem t43807_ok : checkTreeNode 11 72 9 [1,4,0,2,0,3,0,0,6,7] [8] [] t43807 = true := by
  decide +kernel
def t43806 : CertTree := (.branch false t76909 [(2,t76910),(4,t76911),(6,t76912)])
theorem t43806_ok : checkTreeNode 11 72 9 [1,4,0,2,0,3,0,7,6,8] [] [] t43806 = true := by
  dsimp only [t43806, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t76909_ok,t76910_ok,t76911_ok,t76912_ok]
  decide +kernel
def t43805 : CertTree := (.dual 6 [(1,p 0x54a524529029471e394824418820c2)] [])
theorem t43805_ok : checkTreeNode 11 72 9 [1,4,0,2,0,3,8,7,6,0] [] [] t43805 = true := by
  decide +kernel
def t43804 : CertTree := (.conflictDup 3 6 7 9)
theorem t43804_ok : checkTreeNode 11 72 9 [1,4,0,2,8,3,0,7,6,0] [] [] t43804 = true := by
  decide +kernel
def t43803 : CertTree := (.conflictDup 0 3 7 9)
theorem t43803_ok : checkTreeNode 11 72 9 [1,4,8,2,0,3,0,7,6,0] [] [] t43803 = true := by
  decide +kernel
def t43802 : CertTree := (.dual 30 [(1,p 0x15294914a41528e622394834518828c2),(2,p 0x15294914a41520e61e31482c418820c2),(2,p 0x15294914a40f1ce61a29481c318818c2),(1,p 0xa94a48739c294a),(9,p 0x5294)] [])
theorem t43802_ok : checkTreeNode 11 72 9 [1,4,0,2,0,3,0,7,6,0] [8] [] t43802 = true := by
  decide +kernel
def t43801 : CertTree := (.branch false t76905 [(2,t76906),(4,t76907),(6,t76908)])
theorem t43801_ok : checkTreeNode 11 72 9 [1,4,0,2,0,3,0,6,8,7] [] [] t43801 = true := by
  dsimp only [t43801, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t76905_ok,t76906_ok,t76907_ok,t76908_ok]
  decide +kernel
def t43800 : CertTree := (.dual 6 [(1,p 0x54a4a04a4e25261e394824418820c2)] [])
theorem t43800_ok : checkTreeNode 11 72 9 [1,4,0,2,0,3,8,6,0,7] [] [] t43800 = true := by
  decide +kernel
def t43799 : CertTree := (.dual 9997 [(278,p 0x54a4a0a94730939449c834618830c2),(555,p 0x54a4a0a92730839441c834618830c2)] [])
theorem t43799_ok : checkTreeNode 11 72 9 [1,4,0,2,8,3,0,6,0,7] [] [] t43799 = true := by
  decide +kernel
def t43798 : CertTree := (.dual 4 [(1,p 0xa94941120e61a3148)] [])
theorem t43798_ok : checkTreeNode 11 72 9 [1,4,8,2,0,3,0,6,0,7] [] [] t43798 = true := by
  decide +kernel
def t43797 : CertTree := (.dual 30 [(1,p 0xa94941528e622394834518828c2),(2,p 0xa94941520e61e31482c418820c2),(2,p 0xa94940f1ce61a29481c318818c2),(1,p 0x14948739c294a)] [])
theorem t43797_ok : checkTreeNode 11 72 9 [1,4,0,2,0,3,0,6,0,7] [8] [] t43797 = true := by
  decide +kernel
def t43796 : CertTree := (.branch false t76901 [(2,t76902),(4,t76903),(6,t76904)])
theorem t43796_ok : checkTreeNode 11 72 9 [1,4,0,2,0,3,0,6,7,8] [] [] t43796 = true := by
  dsimp only [t43796, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t76901_ok,t76902_ok,t76903_ok,t76904_ok]
  decide +kernel
def t43795 : CertTree := (.dual 10002 [(1667,p 0x54a524529029471e314824418820c2),(1666,p 0xa528294a)] [])
theorem t43795_ok : checkTreeNode 11 72 9 [1,4,0,2,0,3,8,6,7,0] [] [] t43795 = true := by
  decide +kernel
def t43794 : CertTree := (.conflictDup 3 6 7 9)
theorem t43794_ok : checkTreeNode 11 72 9 [1,4,0,2,8,3,0,6,7,0] [] [] t43794 = true := by
  decide +kernel
def t43793 : CertTree := (.conflictDup 0 3 7 9)
theorem t43793_ok : checkTreeNode 11 72 9 [1,4,8,2,0,3,0,6,7,0] [] [] t43793 = true := by
  decide +kernel
def t43792 : CertTree := (.dual 30 [(1,p 0x15294914a41528e622394834518828c2),(2,p 0x15294914a41520e61e31482c418820c2),(2,p 0x15294914a40f1ce61a29481c318818c2),(1,p 0xa94a48739c294a),(9,p 0x5294)] [])
theorem t43792_ok : checkTreeNode 11 72 9 [1,4,0,2,0,3,0,6,7,0] [8] [] t43792 = true := by
  decide +kernel
def t43791 : CertTree := (.advance 5 7 t76900)
theorem t43791_ok : checkTreeNode 11 72 9 [1,4,0,2,0,3,6,0,8,7] [] [] t43791 = true := by
  dsimp only [t43791, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t76900_ok]
  decide +kernel
def t43790 : CertTree := (.dual 6 [(1,p 0x54a4a04a4e25261e394824418820c2)] [])
theorem t43790_ok : checkTreeNode 11 72 9 [1,4,0,2,0,3,6,8,0,7] [] [] t43790 = true := by
  decide +kernel
def t43789 : CertTree := (.dual 9997 [(833,p 0x5552907108308414420834618830c2),(1667,p 0x2a4210),(833,p 0x264210)] [])
theorem t43789_ok : checkTreeNode 11 72 9 [1,4,0,2,8,3,6,0,0,7] [] [] t43789 = true := by
  decide +kernel
def t43788 : CertTree := (.dual 2 [(1,p 0x1544841c314a)] [])
theorem t43788_ok : checkTreeNode 11 72 9 [1,4,8,2,0,3,6,0,0,7] [] [] t43788 = true := by
  decide +kernel
def t43787 : CertTree := (.dual 30 [(1,p 0xaaa520e290622394834518828c2),(2,p 0xaaa520e21061e31482c418820c2),(2,p 0x1529081a29481c318818c2),(1,p 0xa4a4294a)] [])
theorem t43787_ok : checkTreeNode 11 72 9 [1,4,0,2,0,3,6,0,0,7] [8] [] t43787 = true := by
  decide +kernel
def t21376 : CertTree := (.branch false t43832 [(1,t43833),(4,t43834),(6,t43835),(7,t43836)])
theorem t21376_ok : checkTreeNode 11 72 8 [1,0,4,2,0,3,0,0,7,5] [] [] t21376 = true := by
  dsimp only [t21376, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t43832_ok,t43833_ok,t43834_ok,t43835_ok,t43836_ok]
  decide +kernel
def t21375 : CertTree := (.dual 10002 [(1667,p 0xa94941320e61a314818a3122082),(1666,p 0x94a439ce)] [])
theorem t21375_ok : checkTreeNode 11 72 8 [1,0,4,2,0,3,0,7,0,5] [] [] t21375 = true := by
  decide +kernel
def t21374 : CertTree := (.branch false t43827 [(1,t43828),(4,t43829),(7,t43830),(8,t43831)])
theorem t21374_ok : checkTreeNode 11 72 8 [1,0,4,2,0,3,7,0,0,5] [] [] t21374 = true := by
  dsimp only [t21374, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t43827_ok,t43828_ok,t43829_ok,t43830_ok,t43831_ok]
  decide +kernel
def t21373 : CertTree := (.dual 30 [(1,p 0x55554a39841ca1ce4162882),(2,p 0x2aaaa41cc1ce5122082),(2,p 0x1554f1ce60e1882),(1,p 0x52521ce70a1082)] [])
theorem t21373_ok : checkTreeNode 11 72 8 [1,0,4,2,7,3,0,0,0,5] [] [] t21373 = true := by
  decide +kernel
def t21372 : CertTree := (.dual 10001 [(1667,p 0x155511ce61a2948),(1666,p 0x1544f1ce61a2948),(1667,p 0x2239ce)] [])
theorem t21372_ok : checkTreeNode 11 72 8 [1,7,4,2,0,3,0,0,0,5] [] [] t21372 = true := by
  decide +kernel
def t21371 : CertTree := (.dual 30 [(1,p 0x1555528e622394818a3162882),(2,p 0x1555520e61e314814a3122082),(2,p 0xaaa78e730d14a40e1882),(1,p 0xa4a439ce14a50a1082)] [])
theorem t21371_ok : checkTreeNode 11 72 8 [1,0,4,2,0,3,0,0,0,5] [7] [] t21371 = true := by
  decide +kernel
def t21370 : CertTree := (.branch false t43822 [(2,t43823),(4,t43824),(6,t43825),(7,t43826)])
theorem t21370_ok : checkTreeNode 11 72 8 [1,4,0,2,0,3,0,0,7,6] [] [] t21370 = true := by
  dsimp only [t21370, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t43822_ok,t43823_ok,t43824_ok,t43825_ok,t43826_ok]
  decide +kernel
def t21369 : CertTree := (.branch false t43817 [(2,t43818),(4,t43819),(6,t43820),(8,t43821)])
theorem t21369_ok : checkTreeNode 11 72 8 [1,4,0,2,0,3,0,7,0,6] [] [] t21369 = true := by
  dsimp only [t21369, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t43817_ok,t43818_ok,t43819_ok,t43820_ok,t43821_ok]
  decide +kernel
def t21368 : CertTree := (.branch false t43812 [(2,t43813),(4,t43814),(7,t43815),(8,t43816)])
theorem t21368_ok : checkTreeNode 11 72 8 [1,4,0,2,0,3,7,0,0,6] [] [] t21368 = true := by
  dsimp only [t21368, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t43812_ok,t43813_ok,t43814_ok,t43815_ok,t43816_ok]
  decide +kernel
def t21367 : CertTree := (.dual 9997 [(833,p 0xaaaa92730839441c834618830c2),(834,p 0xaa239ce),(833,p 0x264210),(833,p 0x4a52)] [])
theorem t21367_ok : checkTreeNode 11 72 8 [1,4,0,2,7,3,0,0,0,6] [] [] t21367 = true := by
  decide +kernel
def t21366 : CertTree := (.dual 10001 [(1667,p 0x155511ce61a2948),(1666,p 0x1544f1ce61a2948),(1667,p 0x2239ce)] [])
theorem t21366_ok : checkTreeNode 11 72 8 [1,4,7,2,0,3,0,0,0,6] [] [] t21366 = true := by
  decide +kernel
def t21365 : CertTree := (.dual 30 [(1,p 0x1555528e622394834518828c2),(2,p 0x1555520e61e31482c418820c2),(2,p 0x1554f1ce61a29481c318818c2),(1,p 0x14948739c294a)] [])
theorem t21365_ok : checkTreeNode 11 72 8 [1,4,0,2,0,3,0,0,0,6] [7] [] t21365 = true := by
  decide +kernel
def t21364 : CertTree := (.branch false t43807 [(2,t43808),(4,t43809),(6,t43810),(7,t43811)])
theorem t21364_ok : checkTreeNode 11 72 8 [1,4,0,2,0,3,0,0,6,7] [] [] t21364 = true := by
  dsimp only [t21364, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t43807_ok,t43808_ok,t43809_ok,t43810_ok,t43811_ok]
  decide +kernel
def t21363 : CertTree := (.branch false t43802 [(2,t43803),(4,t43804),(6,t43805),(9,t43806)])
theorem t21363_ok : checkTreeNode 11 72 8 [1,4,0,2,0,3,0,7,6,0] [] [] t21363 = true := by
  dsimp only [t21363, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t43802_ok,t43803_ok,t43804_ok,t43805_ok,t43806_ok]
  decide +kernel
def t21362 : CertTree := (.dual 7 [(1,p 0x1529492a4a0e25061e39482c418820c2)] [])
theorem t21362_ok : checkTreeNode 11 72 8 [1,4,0,2,0,3,7,0,6,0] [] [] t21362 = true := by
  decide +kernel
def t21361 : CertTree := (.dual 9999 [(833,p 0x1529492aa92730839441c834618830c2),(1667,p 0xa5284210),(5000,p 0x5294)] [])
theorem t21361_ok : checkTreeNode 11 72 8 [1,4,0,2,7,3,0,0,6,0] [] [] t21361 = true := by
  decide +kernel
def t21360 : CertTree := (.dual 10000 [(385,p 0x1529492aa92730f1ca40e51852882942),(1153,p 0x54a524aa641cc3462902946),(385,p 0xa52839ce),(4615,p 0x5294)] [])
theorem t21360_ok : checkTreeNode 11 72 8 [1,4,7,2,0,3,0,0,6,0] [] [] t21360 = true := by
  decide +kernel
def t21359 : CertTree := (.dual 30 [(1,p 0x2a529255528e622394834518828c2),(2,p 0x2a529255520e61e31482c418820c2),(2,p 0x2a529254f1ce61a29481c318818c2),(1,p 0xa94a48739c294a),(9,p 0x5294)] [])
theorem t21359_ok : checkTreeNode 11 72 8 [1,4,0,2,0,3,0,0,6,0] [7] [] t21359 = true := by
  decide +kernel
def t21358 : CertTree := (.branch false t43797 [(2,t43798),(4,t43799),(6,t43800),(8,t43801)])
theorem t21358_ok : checkTreeNode 11 72 8 [1,4,0,2,0,3,0,6,0,7] [] [] t21358 = true := by
  dsimp only [t21358, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t43797_ok,t43798_ok,t43799_ok,t43800_ok,t43801_ok]
  decide +kernel
def t21357 : CertTree := (.branch false t43792 [(2,t43793),(4,t43794),(6,t43795),(9,t43796)])
theorem t21357_ok : checkTreeNode 11 72 8 [1,4,0,2,0,3,0,6,7,0] [] [] t21357 = true := by
  dsimp only [t21357, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t43792_ok,t43793_ok,t43794_ok,t43795_ok,t43796_ok]
  decide +kernel
def t21356 : CertTree := (.dual 10002 [(833,p 0x1554a4a0524e252622394824418820c2),(834,p 0xaaa525025271e314824418820c2)] [])
theorem t21356_ok : checkTreeNode 11 72 8 [1,4,0,2,0,3,7,6,0,0] [] [] t21356 = true := by
  decide +kernel
def t21355 : CertTree := (.dual 9998 [(833,p 0x1554a4a0a92730939441c834618830c2),(3334,p 0x2a4a52)] [])
theorem t21355_ok : checkTreeNode 11 72 8 [1,4,0,2,7,3,0,6,0,0] [] [] t21355 = true := by
  decide +kernel
def t21354 : CertTree := (.dual 30 [(1,p 0x1554a4a0a9473111ca40c51852882942),(2,p 0x55529282a41cc3c62902946),(2,p 0x2aa94940f1ce61a2948),(1,p 0xa94948739c294a),(9,p 0x5294)] [])
theorem t21354_ok : checkTreeNode 11 72 8 [1,4,7,2,0,3,0,6,0,0] [] [] t21354 = true := by
  decide +kernel
def t21353 : CertTree := (.dual 30 [(1,p 0x2aa94941528e622394834518828c2),(2,p 0x2aa94941520e61e31482c418820c2),(2,p 0x2aa94940f1ce61a29481c318818c2),(1,p 0xa94948739c294a),(9,p 0x5294)] [])
theorem t21353_ok : checkTreeNode 11 72 8 [1,4,0,2,0,3,0,6,0,0] [7] [] t21353 = true := by
  decide +kernel
def t21352 : CertTree := (.branch false t43787 [(2,t43788),(4,t43789),(7,t43790),(8,t43791)])
theorem t21352_ok : checkTreeNode 11 72 8 [1,4,0,2,0,3,6,0,0,7] [] [] t21352 = true := by
  dsimp only [t21352, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t43787_ok,t43788_ok,t43789_ok,t43790_ok,t43791_ok]
  decide +kernel
def t21351 : CertTree := (.dual 10003 [(357,p 0x1529492a4a0e25061e394834518828c2),(1072,p 0x1529492a4a0e25061e394824418820c2)] [])
theorem t21351_ok : checkTreeNode 11 72 8 [1,4,0,2,0,3,6,0,7,0] [] [] t21351 = true := by
  decide +kernel
def t21350 : CertTree := (.dual 10002 [(833,p 0x1554a4a0524e252622394824418820c2),(834,p 0xaaa525025271e314824418820c2)] [])
theorem t21350_ok : checkTreeNode 11 72 8 [1,4,0,2,0,3,6,7,0,0] [] [] t21350 = true := by
  decide +kernel
def t21349 : CertTree := (.conflictDup 3 5 5 7)
theorem t21349_ok : checkTreeNode 11 72 8 [1,4,0,2,7,3,6,0,0,0] [] [] t21349 = true := by
  decide +kernel
def t21348 : CertTree := (.conflictDup 2 4 5 7)
theorem t21348_ok : checkTreeNode 11 72 8 [1,4,7,2,0,3,6,0,0,0] [] [] t21348 = true := by
  decide +kernel
def t21347 : CertTree := (.dual 30 [(1,p 0x2aaaa520e290622394834518828c2),(2,p 0x2aaaa520e21061e31482c418820c2),(2,p 0x55529081a29481c318818c2),(1,p 0x54a4a4294a),(9,p 0x5294)] [])
theorem t21347_ok : checkTreeNode 11 72 8 [1,4,0,2,0,3,6,0,0,0] [7] [] t21347 = true := by
  decide +kernel
def t7913 : CertTree := (.branch false t21371 [(1,t21372),(4,t21373),(6,t21374),(7,t21375),(8,t21376)])
theorem t7913_ok : checkTreeNode 11 72 7 [1,0,4,2,0,3,0,0,0,5] [] [] t7913 = true := by
  dsimp only [t7913, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t21371_ok,t21372_ok,t21373_ok,t21374_ok,t21375_ok,t21376_ok]
  decide +kernel
def t7912 : CertTree := (.branch false t21365 [(2,t21366),(4,t21367),(6,t21368),(7,t21369),(8,t21370)])
theorem t7912_ok : checkTreeNode 11 72 7 [1,4,0,2,0,3,0,0,0,6] [] [] t7912 = true := by
  dsimp only [t7912, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t21365_ok,t21366_ok,t21367_ok,t21368_ok,t21369_ok,t21370_ok]
  decide +kernel
def t7911 : CertTree := (.branch false t21359 [(2,t21360),(4,t21361),(6,t21362),(7,t21363),(9,t21364)])
theorem t7911_ok : checkTreeNode 11 72 7 [1,4,0,2,0,3,0,0,6,0] [] [] t7911 = true := by
  dsimp only [t7911, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t21359_ok,t21360_ok,t21361_ok,t21362_ok,t21363_ok,t21364_ok]
  decide +kernel
def t7910 : CertTree := (.branch false t21353 [(2,t21354),(4,t21355),(6,t21356),(8,t21357),(9,t21358)])
theorem t7910_ok : checkTreeNode 11 72 7 [1,4,0,2,0,3,0,6,0,0] [] [] t7910 = true := by
  dsimp only [t7910, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t21353_ok,t21354_ok,t21355_ok,t21356_ok,t21357_ok,t21358_ok]
  decide +kernel
def t7909 : CertTree := (.branch false t21347 [(2,t21348),(4,t21349),(7,t21350),(8,t21351),(9,t21352)])
theorem t7909_ok : checkTreeNode 11 72 7 [1,4,0,2,0,3,6,0,0,0] [] [] t7909 = true := by
  dsimp only [t7909, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t21347_ok,t21348_ok,t21349_ok,t21350_ok,t21351_ok,t21352_ok]
  decide +kernel
def t7908 : CertTree := (.dual 9998 [(833,p 0x2aaaaa92730839441c834618830c2),(834,p 0x2a9a239ce),(833,p 0xaa64210),(2500,p 0x2a4a52)] [])
theorem t7908_ok : checkTreeNode 11 72 7 [1,4,0,2,6,3,0,0,0,0] [] [] t7908 = true := by
  decide +kernel
def t7907 : CertTree := (.dual 10000 [(263,p 0x2aaaaa92730f1ca40e51852882942),(921,p 0xaaaaaa41cc3462903146),(132,p 0xaaaaa639cc3462903146),(263,p 0xaaa9a239cc2c52902946),(526,p 0x5494a439ce),(658,p 0x2a4a52),(3158,p 0x5294)] [])
theorem t7907_ok : checkTreeNode 11 72 7 [1,4,6,2,0,3,0,0,0,0] [] [] t7907 = true := by
  decide +kernel
def t7906 : CertTree := (.dual 30 [(1,p 0x55555528e622394834518828c2),(2,p 0x55555520e61e31482c418820c2),(2,p 0x55554f1ce61a29481c318818c2),(1,p 0xa94948739c294a),(9,p 0x5294)] [])
theorem t7906_ok : checkTreeNode 11 72 7 [1,4,0,2,0,3,0,0,0,0] [6] [] t7906 = true := by
  decide +kernel
def t2275 : CertTree := (.advance 2 4 t7913)
theorem t2275_ok : checkTreeNode 11 72 6 [1,0,4,2,0,3,0,0,0,5] [] [] t2275 = true := by
  dsimp only [t2275, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t7913_ok]
  decide +kernel
def t2274 : CertTree := (.dual 10000 [(385,p 0x2a529255524e61e39481ca3162882),(1153,p 0x2a529255320e61a314814a3122082),(385,p 0xa52839ce),(4615,p 0x5294)] [])
theorem t2274_ok : checkTreeNode 11 72 6 [1,0,4,2,0,3,0,0,5,0] [] [] t2274 = true := by
  decide +kernel
def t2273 : CertTree := (.dual 10002 [(833,p 0x2aa94941520e61e314818a3122082),(834,p 0x2aa94941320e61a314814a3122082),(416,p 0xaa64a50)] [])
theorem t2273_ok : checkTreeNode 11 72 6 [1,0,4,2,0,3,0,5,0,0] [] [] t2273 = true := by
  decide +kernel
def t2272 : CertTree := (.dual 8 [(1,p 0x2aaaa520e25061e394818a3122082),(1,p 0x1525290a1082)] [])
theorem t2272_ok : checkTreeNode 11 72 6 [1,0,4,2,0,3,5,0,0,0] [] [] t2272 = true := by
  decide +kernel
def t2271 : CertTree := (.dual 30 [(1,p 0x1555554a39841ca1ce4162882),(2,p 0xaaaaaa41cc1ce5122082),(2,p 0x55554f1ce60e1882),(1,p 0x2a52521ce70a1082),(9,p 0x5294)] [])
theorem t2271_ok : checkTreeNode 11 72 6 [1,0,4,2,5,3,0,0,0,0] [] [] t2271 = true := by
  decide +kernel
def t2270 : CertTree := (.conflictDup 0 2 2 4)
theorem t2270_ok : checkTreeNode 11 72 6 [1,5,4,2,0,3,0,0,0,0] [] [] t2270 = true := by
  decide +kernel
def t2269 : CertTree := (.dual 30 [(1,p 0x55555528e622394818a3162882),(2,p 0x55555520e61e314814a3122082),(2,p 0x2aaaa78e730d14a40e1882),(1,p 0x54a4a439ce14a50a1082),(9,p 0x5294)] [])
theorem t2269_ok : checkTreeNode 11 72 6 [1,0,4,2,0,3,0,0,0,0] [5] [] t2269 = true := by
  decide +kernel
def t2268 : CertTree := (.branch false t7906 [(2,t7907),(4,t7908),(6,t7909),(7,t7910),(8,t7911),(9,t7912)])
theorem t2268_ok : checkTreeNode 11 72 6 [1,4,0,2,0,3,0,0,0,0] [] [] t2268 = true := by
  dsimp only [t2268, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t7906_ok,t7907_ok,t7908_ok,t7909_ok,t7910_ok,t7911_ok,t7912_ok]
  decide +kernel
def t468 : CertTree := (.dual 10004 [(650,p 0x55555528e612728939069a3082),(73,p 0x55554f1ce60e728739069a3082),(606,p 0x5554c739c48a1082),(58,p 0x1554942048a1082),(607,p 0x1529290a1082)] [])
theorem t468_ok : checkTreeNode 11 72 5 [1,0,0,2,4,3,0,0,0,0] [] [] t468 = true := by
  decide +kernel
def t467 : CertTree := (.branch false t2269 [(1,t2270),(4,t2271),(6,t2272),(7,t2273),(8,t2274),(9,t2275)])
theorem t467_ok : checkTreeNode 11 72 5 [1,0,4,2,0,3,0,0,0,0] [] [] t467 = true := by
  dsimp only [t467, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t2269_ok,t2270_ok,t2271_ok,t2272_ok,t2273_ok,t2274_ok,t2275_ok]
  decide +kernel
def t466 : CertTree := (.advance 0 2 t2268)
theorem t466_ok : checkTreeNode 11 72 5 [1,4,0,2,0,3,0,0,0,0] [] [] t466 = true := by
  dsimp only [t466, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t2268_ok]
  decide +kernel
end Pure11L72
