import Pure11L72C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000

namespace Pure11L72
open LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge
open LeapsInBounds.Golomb
def t228627 : CertTree := (.conflictDup 2 6 6 10)
theorem t228627_ok : checkTreeNode 11 72 17 [1,4,9,16,2,6,11,12,3,7] [] [] t228627 = true := by
  decide +kernel
def t228626 : CertTree := (.dual 1 [] [])
theorem t228626_ok : checkTreeNode 11 72 17 [1,4,9,0,2,6,11,12,3,7] [16] [] t228626 = true := by
  decide +kernel
def t226111 : CertTree := (.branch false t228626 [(3,t228627)])
theorem t226111_ok : checkTreeNode 11 72 16 [1,4,9,0,2,6,11,12,3,7] [] [] t226111 = true := by
  dsimp only [t226111, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t228626_ok,t228627_ok]
  decide +kernel
def t220949 : CertTree := (.conflictDup 4 6 6 9)
theorem t220949_ok : checkTreeNode 11 72 15 [1,4,0,10,2,14,7,6,3,8] [] [] t220949 = true := by
  decide +kernel
def t220948 : CertTree := (.conflictDup 2 4 6 10)
theorem t220948_ok : checkTreeNode 11 72 15 [1,4,14,10,2,0,7,6,3,8] [] [] t220948 = true := by
  decide +kernel
def t220947 : CertTree := (.dual 30 [(1,p 0x548314398834518828c2),(2,p 0x44731431882c418820c2),(2,p 0x1e318a1c318818c2),(1,p 0x318c)] [])
theorem t220947_ok : checkTreeNode 11 72 15 [1,4,0,10,2,0,7,6,3,8] [14] [] t220947 = true := by
  decide +kernel
def t220946 : CertTree := (.conflictDup 4 7 7 9)
theorem t220946_ok : checkTreeNode 11 72 15 [1,4,8,0,2,9,6,14,3,7] [] [] t220946 = true := by
  decide +kernel
def t220945 : CertTree := (.dual 1 [(1,p 0x4210)] [])
theorem t220945_ok : checkTreeNode 11 72 15 [1,4,8,14,2,9,6,0,3,7] [] [] t220945 = true := by
  decide +kernel
def t220944 : CertTree := (.dual 4 [(1,p 0xa4202908),(1,p 0x84202908)] [])
theorem t220944_ok : checkTreeNode 11 72 15 [1,4,8,0,2,9,6,0,3,7] [14] [] t220944 = true := by
  decide +kernel
def t220943 : CertTree := (.conflictDup 3 7 7 10)
theorem t220943_ok : checkTreeNode 11 72 15 [1,4,0,10,2,7,6,14,3,8] [] [] t220943 = true := by
  decide +kernel
def t220942 : CertTree := (.conflictDup 0 3 3 6)
theorem t220942_ok : checkTreeNode 11 72 15 [1,4,14,10,2,7,6,0,3,8] [] [] t220942 = true := by
  decide +kernel
def t220941 : CertTree := (.dual 30 [(1,p 0xa94838a418420a34518828c2),(2,p 0x54a41c420c2c418820c2),(2,p 0x52101c318818c2)] [])
theorem t220941_ok : checkTreeNode 11 72 15 [1,4,0,10,2,7,6,0,3,8] [14] [] t220941 = true := by
  decide +kernel
def t220940 : CertTree := (.conflictDup 1 6 6 10)
theorem t220940_ok : checkTreeNode 11 72 15 [1,4,14,9,2,6,13,12,3,7] [] [] t220940 = true := by
  decide +kernel
def t220939 : CertTree := (.dual 30 [(1,p 0x34518828c2),(2,p 0x2c418820c2),(2,p 0x1c318818c2)] [])
theorem t220939_ok : checkTreeNode 11 72 15 [1,4,0,9,2,6,13,12,3,7] [14] [] t220939 = true := by
  decide +kernel
def t220938 : CertTree := (.conflictDup 2 4 7 10)
theorem t220938_ok : checkTreeNode 11 72 15 [1,4,14,9,2,6,12,13,3,7] [] [] t220938 = true := by
  decide +kernel
def t220937 : CertTree := (.dual 30 [(1,p 0x34518828c2),(2,p 0x2c418820c2),(2,p 0x1c318818c2)] [])
theorem t220937_ok : checkTreeNode 11 72 15 [1,4,0,9,2,6,12,13,3,7] [14] [] t220937 = true := by
  decide +kernel
def t220936 : CertTree := (.advance 7 9 t226111)
theorem t220936_ok : checkTreeNode 11 72 15 [1,4,9,0,2,6,11,12,3,7] [] [] t220936 = true := by
  dsimp only [t220936, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t226111_ok]
  decide +kernel
def t220935 : CertTree := (.conflictDup 0 3 7 10)
theorem t220935_ok : checkTreeNode 11 72 15 [1,4,14,6,2,13,11,9,3,7] [] [] t220935 = true := by
  decide +kernel
def t220934 : CertTree := (.dual 30 [(1,p 0x34518828c2),(2,p 0x2c418820c2),(2,p 0x1c318818c2)] [])
theorem t220934_ok : checkTreeNode 11 72 15 [1,4,0,6,2,13,11,9,3,7] [14] [] t220934 = true := by
  decide +kernel
def t209076 : CertTree := (.branch false t220947 [(2,t220948),(5,t220949)])
theorem t209076_ok : checkTreeNode 11 72 14 [1,4,0,10,2,0,7,6,3,8] [] [] t209076 = true := by
  dsimp only [t209076, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t220947_ok,t220948_ok,t220949_ok]
  decide +kernel
def t209075 : CertTree := (.branch false t220944 [(3,t220945),(7,t220946)])
theorem t209075_ok : checkTreeNode 11 72 14 [1,4,8,0,2,9,6,0,3,7] [] [] t209075 = true := by
  dsimp only [t209075, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t220944_ok,t220945_ok,t220946_ok]
  decide +kernel
def t209074 : CertTree := (.branch false t220941 [(2,t220942),(7,t220943)])
theorem t209074_ok : checkTreeNode 11 72 14 [1,4,0,10,2,7,6,0,3,8] [] [] t209074 = true := by
  dsimp only [t209074, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t220941_ok,t220942_ok,t220943_ok]
  decide +kernel
def t209073 : CertTree := (.conflictDup 5 7 7 9)
theorem t209073_ok : checkTreeNode 11 72 14 [1,4,0,7,2,10,6,13,3,8] [] [] t209073 = true := by
  decide +kernel
def t209072 : CertTree := (.conflictDup 0 3 4 7)
theorem t209072_ok : checkTreeNode 11 72 14 [1,4,13,7,2,10,6,0,3,8] [] [] t209072 = true := by
  decide +kernel
def t209071 : CertTree := (.dual 30 [(1,p 0xa94838a418420a34518828c2),(2,p 0x54a41c420c2c418820c2),(2,p 0x52101c318818c2)] [])
theorem t209071_ok : checkTreeNode 11 72 14 [1,4,0,7,2,10,6,0,3,8] [13] [] t209071 = true := by
  decide +kernel
def t209070 : CertTree := (.conflictDup 5 7 7 10)
theorem t209070_ok : checkTreeNode 11 72 14 [1,4,11,0,2,6,13,9,3,7] [] [] t209070 = true := by
  decide +kernel
def t209069 : CertTree := (.conflictDup 1 3 3 5)
theorem t209069_ok : checkTreeNode 11 72 14 [1,4,11,13,2,6,0,9,3,7] [] [] t209069 = true := by
  decide +kernel
def t209068 : CertTree := (.dual 2 [(1,p 0x3c73982908)] [])
theorem t209068_ok : checkTreeNode 11 72 14 [1,4,11,0,2,6,0,9,3,7] [13] [] t209068 = true := by
  decide +kernel
def t209067 : CertTree := (.branch false t220939 [(2,t220940)])
theorem t209067_ok : checkTreeNode 11 72 14 [1,4,0,9,2,6,13,12,3,7] [] [] t209067 = true := by
  dsimp only [t209067, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t220939_ok,t220940_ok]
  decide +kernel
def t209066 : CertTree := (.conflictDup 2 4 7 10)
theorem t209066_ok : checkTreeNode 11 72 14 [1,4,13,9,2,6,0,12,3,7] [] [] t209066 = true := by
  decide +kernel
def t209065 : CertTree := (.dual 30 [(1,p 0xa94730839439c834518828c2),(2,p 0x54839839ca2c418820c2),(2,p 0x1e39cc1c318818c2),(1,p 0x39ce)] [])
theorem t209065_ok : checkTreeNode 11 72 14 [1,4,0,9,2,6,0,12,3,7] [13] [] t209065 = true := by
  decide +kernel
def t209064 : CertTree := (.branch false t220937 [(2,t220938)])
theorem t209064_ok : checkTreeNode 11 72 14 [1,4,0,9,2,6,12,13,3,7] [] [] t209064 = true := by
  dsimp only [t209064, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t220937_ok,t220938_ok]
  decide +kernel
def t209063 : CertTree := (.conflictDup 0 3 5 7)
theorem t209063_ok : checkTreeNode 11 72 14 [1,4,13,9,2,6,12,0,3,7] [] [] t209063 = true := by
  decide +kernel
def t209062 : CertTree := (.dual 30 [(1,p 0xa94838a418420a34518828c2),(2,p 0x54a41c420c2c418820c2),(2,p 0x52101c318818c2)] [])
theorem t209062_ok : checkTreeNode 11 72 14 [1,4,0,9,2,6,12,0,3,7] [13] [] t209062 = true := by
  decide +kernel
def t209061 : CertTree := (.advance 0 3 t220936)
theorem t209061_ok : checkTreeNode 11 72 14 [1,4,9,0,2,6,11,12,3,7] [] [] t209061 = true := by
  dsimp only [t209061, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t220936_ok]
  decide +kernel
def t209060 : CertTree := (.conflictDup 5 7 7 10)
theorem t209060_ok : checkTreeNode 11 72 14 [1,4,11,0,2,6,13,7,3,9] [] [] t209060 = true := by
  decide +kernel
def t209059 : CertTree := (.conflictDup 1 3 3 5)
theorem t209059_ok : checkTreeNode 11 72 14 [1,4,11,13,2,6,0,7,3,9] [] [] t209059 = true := by
  decide +kernel
def t209058 : CertTree := (.dual 30 [(1,p 0xa94730839478c41852082902),(2,p 0xa90730739468a41842082102),(2,p 0x3c73982908),(1,p 0x739c2108)] [])
theorem t209058_ok : checkTreeNode 11 72 14 [1,4,11,0,2,6,0,7,3,9] [13] [] t209058 = true := by
  decide +kernel
def t209057 : CertTree := (.branch false t220934 [(2,t220935)])
theorem t209057_ok : checkTreeNode 11 72 14 [1,4,0,6,2,13,11,9,3,7] [] [] t209057 = true := by
  dsimp only [t209057, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t220934_ok,t220935_ok]
  decide +kernel
def t209056 : CertTree := (.conflictDup 2 4 7 10)
theorem t209056_ok : checkTreeNode 11 72 14 [1,4,13,6,2,0,11,9,3,7] [] [] t209056 = true := by
  decide +kernel
def t209055 : CertTree := (.dual 9 [(1,p 0x44731431882c518828c2)] [])
theorem t209055_ok : checkTreeNode 11 72 14 [1,4,0,6,2,0,11,9,3,7] [13] [] t209055 = true := by
  decide +kernel
def t209054 : CertTree := (.conflictDup 5 7 7 10)
theorem t209054_ok : checkTreeNode 11 72 14 [1,4,0,6,2,9,13,12,3,7] [] [] t209054 = true := by
  decide +kernel
def t209053 : CertTree := (.conflictDup 1 3 3 6)
theorem t209053_ok : checkTreeNode 11 72 14 [1,4,13,6,2,9,0,12,3,7] [] [] t209053 = true := by
  decide +kernel
def t209052 : CertTree := (.dual 30 [(1,p 0xa94730839439c834518828c2),(2,p 0x54839839ca2c418820c2),(2,p 0x1e39cc1c318818c2),(1,p 0x39ce)] [])
theorem t209052_ok : checkTreeNode 11 72 14 [1,4,0,6,2,9,0,12,3,7] [13] [] t209052 = true := by
  decide +kernel
def t209051 : CertTree := (.conflictDup 4 7 7 10)
theorem t209051_ok : checkTreeNode 11 72 14 [1,4,0,6,2,9,12,13,3,7] [] [] t209051 = true := by
  decide +kernel
def t209050 : CertTree := (.conflictDup 2 5 5 7)
theorem t209050_ok : checkTreeNode 11 72 14 [1,4,13,6,2,9,12,0,3,7] [] [] t209050 = true := by
  decide +kernel
def t209049 : CertTree := (.dual 30 [(1,p 0xa94838a418420a34518828c2),(2,p 0x54a41c420c2c418820c2),(2,p 0x52101c318818c2)] [])
theorem t209049_ok : checkTreeNode 11 72 14 [1,4,0,6,2,9,12,0,3,7] [13] [] t209049 = true := by
  decide +kernel
def t209048 : CertTree := (.conflictDup 3 6 6 9)
theorem t209048_ok : checkTreeNode 11 72 14 [1,4,0,6,2,13,11,7,3,9] [] [] t209048 = true := by
  decide +kernel
def t209047 : CertTree := (.conflictDup 2 4 7 10)
theorem t209047_ok : checkTreeNode 11 72 14 [1,4,13,6,2,0,11,7,3,9] [] [] t209047 = true := by
  decide +kernel
def t209046 : CertTree := (.dual 30 [(1,p 0x548314398834518828c2),(2,p 0x44731431882c418820c2),(2,p 0x1e318a1c318818c2),(1,p 0x318c)] [])
theorem t209046_ok : checkTreeNode 11 72 14 [1,4,0,6,2,0,11,7,3,9] [13] [] t209046 = true := by
  decide +kernel
def t186432 : CertTree := (.conflictDup 4 6 6 8)
theorem t186432_ok : checkTreeNode 11 72 13 [1,4,0,11,2,12,8,6,3,7] [] [] t186432 = true := by
  decide +kernel
def t186431 : CertTree := (.conflictDup 1 3 7 10)
theorem t186431_ok : checkTreeNode 11 72 13 [1,4,12,11,2,0,8,6,3,7] [] [] t186431 = true := by
  decide +kernel
def t186430 : CertTree := (.dual 30 [(1,p 0x548314398834518828c2),(2,p 0x44731431882c418820c2),(2,p 0x1e318a1c318818c2),(1,p 0x318c)] [])
theorem t186430_ok : checkTreeNode 11 72 13 [1,4,0,11,2,0,8,6,3,7] [12] [] t186430 = true := by
  decide +kernel
def t186429 : CertTree := (.advance 6 8 t209076)
theorem t186429_ok : checkTreeNode 11 72 13 [1,4,0,10,2,0,7,6,3,8] [] [] t186429 = true := by
  dsimp only [t186429, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t209076_ok]
  decide +kernel
def t186428 : CertTree := (.advance 0 3 t209075)
theorem t186428_ok : checkTreeNode 11 72 13 [1,4,8,0,2,9,6,0,3,7] [] [] t186428 = true := by
  dsimp only [t186428, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t209075_ok]
  decide +kernel
def t186427 : CertTree := (.advance 5 7 t209074)
theorem t186427_ok : checkTreeNode 11 72 13 [1,4,0,10,2,7,6,0,3,8] [] [] t186427 = true := by
  dsimp only [t186427, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t209074_ok]
  decide +kernel
def t186426 : CertTree := (.conflictDup 3 6 7 10)
theorem t186426_ok : checkTreeNode 11 72 13 [1,4,0,7,2,12,6,10,3,8] [] [] t186426 = true := by
  decide +kernel
def t186425 : CertTree := (.conflictDup 2 5 7 10)
theorem t186425_ok : checkTreeNode 11 72 13 [1,4,12,7,2,0,6,10,3,8] [] [] t186425 = true := by
  decide +kernel
def t186424 : CertTree := (.dual 30 [(1,p 0x548314398834518828c2),(2,p 0x44731431882c418820c2),(2,p 0x1e318a1c318818c2),(1,p 0x318c)] [])
theorem t186424_ok : checkTreeNode 11 72 13 [1,4,0,7,2,0,6,10,3,8] [12] [] t186424 = true := by
  decide +kernel
def t186423 : CertTree := (.branch false t209071 [(2,t209072),(7,t209073)])
theorem t186423_ok : checkTreeNode 11 72 13 [1,4,0,7,2,10,6,0,3,8] [] [] t186423 = true := by
  dsimp only [t186423, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t209071_ok,t209072_ok,t209073_ok]
  decide +kernel
def t186422 : CertTree := (.branch false t209068 [(3,t209069),(6,t209070)])
theorem t186422_ok : checkTreeNode 11 72 13 [1,4,11,0,2,6,0,9,3,7] [] [] t186422 = true := by
  dsimp only [t186422, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t209068_ok,t209069_ok,t209070_ok]
  decide +kernel
def t186421 : CertTree := (.conflictDup 3 5 7 9)
theorem t186421_ok : checkTreeNode 11 72 13 [1,4,0,12,2,6,9,11,3,7] [] [] t186421 = true := by
  decide +kernel
def t186420 : CertTree := (.conflictDup 0 3 4 7)
theorem t186420_ok : checkTreeNode 11 72 13 [1,4,12,0,2,6,9,11,3,7] [] [] t186420 = true := by
  decide +kernel
def t186419 : CertTree := (.dual 30 [(1,p 0xf34518828c2),(2,p 0xd2c418820c2),(2,p 0xb1c318818c2),(1,p 0x2108)] [])
theorem t186419_ok : checkTreeNode 11 72 13 [1,4,0,0,2,6,9,11,3,7] [12] [] t186419 = true := by
  decide +kernel
def t186418 : CertTree := (.conflictDup 5 7 7 9)
theorem t186418_ok : checkTreeNode 11 72 13 [1,4,0,11,2,6,9,12,3,7] [] [] t186418 = true := by
  decide +kernel
def t186417 : CertTree := (.conflictDup 0 3 4 7)
theorem t186417_ok : checkTreeNode 11 72 13 [1,4,12,11,2,6,9,0,3,7] [] [] t186417 = true := by
  decide +kernel
def t186416 : CertTree := (.dual 30 [(1,p 0xa94838a418420a34518828c2),(2,p 0x54a41c420c2c418820c2),(2,p 0x52101c318818c2)] [])
theorem t186416_ok : checkTreeNode 11 72 13 [1,4,0,11,2,6,9,0,3,7] [12] [] t186416 = true := by
  decide +kernel
def t186415 : CertTree := (.branch false t209065 [(2,t209066),(6,t209067)])
theorem t186415_ok : checkTreeNode 11 72 13 [1,4,0,9,2,6,0,12,3,7] [] [] t186415 = true := by
  dsimp only [t186415, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t209065_ok,t209066_ok,t209067_ok]
  decide +kernel
def t186414 : CertTree := (.branch false t209062 [(2,t209063),(7,t209064)])
theorem t186414_ok : checkTreeNode 11 72 13 [1,4,0,9,2,6,12,0,3,7] [] [] t186414 = true := by
  dsimp only [t186414, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t209062_ok,t209063_ok,t209064_ok]
  decide +kernel
def t186413 : CertTree := (.conflictDup 0 3 3 6)
theorem t186413_ok : checkTreeNode 11 72 13 [1,4,12,9,2,6,0,0,3,7] [] [] t186413 = true := by
  decide +kernel
def t186412 : CertTree := (.dual 30 [(1,p 0x2aa94730839439c834518828c2),(2,p 0x1554839839ca2c418820c2),(2,p 0xa9e39cc1c318818c2),(1,p 0x39ce)] [])
theorem t186412_ok : checkTreeNode 11 72 13 [1,4,0,9,2,6,0,0,3,7] [12] [] t186412 = true := by
  decide +kernel
def t186411 : CertTree := (.advance 1 3 t209061)
theorem t186411_ok : checkTreeNode 11 72 13 [1,4,9,0,2,6,11,12,3,7] [] [] t186411 = true := by
  dsimp only [t186411, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t209061_ok]
  decide +kernel
def t186410 : CertTree := (.conflictDup 0 3 3 5)
theorem t186410_ok : checkTreeNode 11 72 13 [1,4,9,12,2,6,11,0,3,7] [] [] t186410 = true := by
  decide +kernel
def t186409 : CertTree := (.dual 30 [(1,p 0x15290714830841478c41852082902),(2,p 0xa94838841868a41842082102),(2,p 0xa4202908),(1,p 0x2108)] [])
theorem t186409_ok : checkTreeNode 11 72 13 [1,4,9,0,2,6,11,0,3,7] [12] [] t186409 = true := by
  decide +kernel
def t186408 : CertTree := (.branch false t209058 [(3,t209059),(6,t209060)])
theorem t186408_ok : checkTreeNode 11 72 13 [1,4,11,0,2,6,0,7,3,9] [] [] t186408 = true := by
  dsimp only [t186408, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t209058_ok,t209059_ok,t209060_ok]
  decide +kernel
def t186407 : CertTree := (.branch false t209055 [(2,t209056),(5,t209057)])
theorem t186407_ok : checkTreeNode 11 72 13 [1,4,0,6,2,0,11,9,3,7] [] [] t186407 = true := by
  dsimp only [t186407, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t209055_ok,t209056_ok,t209057_ok]
  decide +kernel
def t186406 : CertTree := (.conflictDup 5 7 7 10)
theorem t186406_ok : checkTreeNode 11 72 13 [1,4,0,6,2,12,9,11,3,7] [] [] t186406 = true := by
  decide +kernel
def t186405 : CertTree := (.conflictDup 0 4 6 9)
theorem t186405_ok : checkTreeNode 11 72 13 [1,4,12,6,2,0,9,11,3,7] [] [] t186405 = true := by
  decide +kernel
def t186404 : CertTree := (.dual 7 [(1,p 0x3c631431882c418820c2)] [])
theorem t186404_ok : checkTreeNode 11 72 13 [1,4,0,6,2,0,9,11,3,7] [12] [] t186404 = true := by
  decide +kernel
def t186403 : CertTree := (.conflictDup 4 7 7 10)
theorem t186403_ok : checkTreeNode 11 72 13 [1,4,0,6,2,11,9,12,3,7] [] [] t186403 = true := by
  decide +kernel
def t186402 : CertTree := (.conflictDup 2 5 5 7)
theorem t186402_ok : checkTreeNode 11 72 13 [1,4,12,6,2,11,9,0,3,7] [] [] t186402 = true := by
  decide +kernel
def t186401 : CertTree := (.dual 30 [(1,p 0xa94838a418420a34518828c2),(2,p 0x54a41c420c2c418820c2),(2,p 0x52101c318818c2)] [])
theorem t186401_ok : checkTreeNode 11 72 13 [1,4,0,6,2,11,9,0,3,7] [12] [] t186401 = true := by
  decide +kernel
def t186400 : CertTree := (.branch false t209052 [(2,t209053),(6,t209054)])
theorem t186400_ok : checkTreeNode 11 72 13 [1,4,0,6,2,9,0,12,3,7] [] [] t186400 = true := by
  dsimp only [t186400, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t209052_ok,t209053_ok,t209054_ok]
  decide +kernel
def t186399 : CertTree := (.branch false t209049 [(2,t209050),(7,t209051)])
theorem t186399_ok : checkTreeNode 11 72 13 [1,4,0,6,2,9,12,0,3,7] [] [] t186399 = true := by
  dsimp only [t186399, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t209049_ok,t209050_ok,t209051_ok]
  decide +kernel
def t186398 : CertTree := (.conflictDup 0 3 3 6)
theorem t186398_ok : checkTreeNode 11 72 13 [1,4,12,6,2,9,0,0,3,7] [] [] t186398 = true := by
  decide +kernel
def t186397 : CertTree := (.dual 30 [(1,p 0x2aa94730839439c834518828c2),(2,p 0x1554839839ca2c418820c2),(2,p 0xa9e39cc1c318818c2),(1,p 0x39ce)] [])
theorem t186397_ok : checkTreeNode 11 72 13 [1,4,0,6,2,9,0,0,3,7] [12] [] t186397 = true := by
  decide +kernel
def t186396 : CertTree := (.branch false t209046 [(2,t209047),(5,t209048)])
theorem t186396_ok : checkTreeNode 11 72 13 [1,4,0,6,2,0,11,7,3,9] [] [] t186396 = true := by
  dsimp only [t186396, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t209046_ok,t209047_ok,t209048_ok]
  decide +kernel
def t155165 : CertTree := (.dual 3 [(1,p 0xb1c318818c2)] [])
theorem t155165_ok : checkTreeNode 11 72 12 [1,4,0,0,2,11,8,6,3,7] [] [] t155165 = true := by
  decide +kernel
def t155164 : CertTree := (.branch false t186430 [(2,t186431),(5,t186432)])
theorem t155164_ok : checkTreeNode 11 72 12 [1,4,0,11,2,0,8,6,3,7] [] [] t155164 = true := by
  dsimp only [t155164, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t186430_ok,t186431_ok,t186432_ok]
  decide +kernel
def t155163 : CertTree := (.conflictDup 0 3 7 10)
theorem t155163_ok : checkTreeNode 11 72 12 [1,4,11,0,2,0,8,6,3,7] [] [] t155163 = true := by
  decide +kernel
def t155162 : CertTree := (.dual 30 [(1,p 0xa90628f34518828c2),(2,p 0x88e628d2c418820c2),(2,p 0x78c628b1c318818c2),(1,p 0x63182108)] [])
theorem t155162_ok : checkTreeNode 11 72 12 [1,4,0,0,2,0,8,6,3,7] [11] [] t155162 = true := by
  decide +kernel
def t155161 : CertTree := (.advance 3 5 t186429)
theorem t155161_ok : checkTreeNode 11 72 12 [1,4,0,10,2,0,7,6,3,8] [] [] t155161 = true := by
  dsimp only [t155161, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t186429_ok]
  decide +kernel
def t155160 : CertTree := (.advance 1 3 t186428)
theorem t155160_ok : checkTreeNode 11 72 12 [1,4,8,0,2,9,6,0,3,7] [] [] t155160 = true := by
  dsimp only [t155160, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t186428_ok]
  decide +kernel
def t155159 : CertTree := (.advance 3 5 t186427)
theorem t155159_ok : checkTreeNode 11 72 12 [1,4,0,10,2,7,6,0,3,8] [] [] t155159 = true := by
  dsimp only [t155159, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t186427_ok]
  decide +kernel
def t155158 : CertTree := (.branch false t186424 [(2,t186425),(5,t186426)])
theorem t155158_ok : checkTreeNode 11 72 12 [1,4,0,7,2,0,6,10,3,8] [] [] t155158 = true := by
  dsimp only [t155158, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t186424_ok,t186425_ok,t186426_ok]
  decide +kernel
def t155157 : CertTree := (.advance 4 6 t186423)
theorem t155157_ok : checkTreeNode 11 72 12 [1,4,0,7,2,10,6,0,3,8] [] [] t155157 = true := by
  dsimp only [t155157, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t186423_ok]
  decide +kernel
def t155156 : CertTree := (.conflictDup 4 7 7 10)
theorem t155156_ok : checkTreeNode 11 72 12 [1,4,0,0,2,6,11,9,3,7] [] [] t155156 = true := by
  decide +kernel
def t155155 : CertTree := (.conflictDup 3 6 7 10)
theorem t155155_ok : checkTreeNode 11 72 12 [1,4,0,11,2,6,0,9,3,7] [] [] t155155 = true := by
  decide +kernel
def t155154 : CertTree := (.advance 7 9 t186422)
theorem t155154_ok : checkTreeNode 11 72 12 [1,4,11,0,2,6,0,9,3,7] [] [] t155154 = true := by
  dsimp only [t155154, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t186422_ok]
  decide +kernel
def t155153 : CertTree := (.dual 30 [(1,p 0x1528e610728f34518828c2),(2,p 0x1520e60e728d2c418820c2),(2,p 0x78e730b1c318818c2),(1,p 0x739c2108)] [])
theorem t155153_ok : checkTreeNode 11 72 12 [1,4,0,0,2,6,0,9,3,7] [11] [] t155153 = true := by
  decide +kernel
def t155152 : CertTree := (.branch false t186419 [(2,t186420),(3,t186421)])
theorem t155152_ok : checkTreeNode 11 72 12 [1,4,0,0,2,6,9,11,3,7] [] [] t155152 = true := by
  dsimp only [t155152, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t186419_ok,t186420_ok,t186421_ok]
  decide +kernel
def t155151 : CertTree := (.branch false t186416 [(2,t186417),(7,t186418)])
theorem t155151_ok : checkTreeNode 11 72 12 [1,4,0,11,2,6,9,0,3,7] [] [] t155151 = true := by
  dsimp only [t155151, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t186416_ok,t186417_ok,t186418_ok]
  decide +kernel
def t155150 : CertTree := (.conflictDup 1 3 5 7)
theorem t155150_ok : checkTreeNode 11 72 12 [1,4,11,0,2,6,9,0,3,7] [] [] t155150 = true := by
  decide +kernel
def t155149 : CertTree := (.dual 30 [(1,p 0x2a520e290610828f34518828c2),(2,p 0x15290710830d2c418820c2),(2,p 0x14840b1c318818c2),(1,p 0x2108)] [])
theorem t155149_ok : checkTreeNode 11 72 12 [1,4,0,0,2,6,9,0,3,7] [11] [] t155149 = true := by
  decide +kernel
def t155148 : CertTree := (.branch false t186412 [(2,t186413),(6,t186414),(7,t186415)])
theorem t155148_ok : checkTreeNode 11 72 12 [1,4,0,9,2,6,0,0,3,7] [] [] t155148 = true := by
  dsimp only [t155148, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t186412_ok,t186413_ok,t186414_ok,t186415_ok]
  decide +kernel
def t155147 : CertTree := (.conflictDup 0 3 7 9)
theorem t155147_ok : checkTreeNode 11 72 12 [1,4,9,0,2,6,0,11,3,7] [] [] t155147 = true := by
  decide +kernel
def t155146 : CertTree := (.branch false t186409 [(3,t186410),(7,t186411)])
theorem t155146_ok : checkTreeNode 11 72 12 [1,4,9,0,2,6,11,0,3,7] [] [] t155146 = true := by
  dsimp only [t155146, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t186409_ok,t186410_ok,t186411_ok]
  decide +kernel
def t155145 : CertTree := (.conflictDup 1 3 3 5)
theorem t155145_ok : checkTreeNode 11 72 12 [1,4,9,11,2,6,0,0,3,7] [] [] t155145 = true := by
  decide +kernel
def t155144 : CertTree := (.dual 30 [(1,p 0x2aa94730839478c41852082902),(2,p 0x2aa90730739468a41842082102),(2,p 0x153c73982908),(1,p 0x739c2108)] [])
theorem t155144_ok : checkTreeNode 11 72 12 [1,4,9,0,2,6,0,0,3,7] [11] [] t155144 = true := by
  decide +kernel
def t155143 : CertTree := (.conflictDup 4 7 7 10)
theorem t155143_ok : checkTreeNode 11 72 12 [1,4,0,0,2,6,11,7,3,9] [] [] t155143 = true := by
  decide +kernel
def t155142 : CertTree := (.conflictDup 3 6 7 10)
theorem t155142_ok : checkTreeNode 11 72 12 [1,4,0,11,2,6,0,7,3,9] [] [] t155142 = true := by
  decide +kernel
def t155141 : CertTree := (.advance 8 10 t186408)
theorem t155141_ok : checkTreeNode 11 72 12 [1,4,11,0,2,6,0,7,3,9] [] [] t155141 = true := by
  dsimp only [t155141, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t186408_ok]
  decide +kernel
def t155140 : CertTree := (.dual 30 [(1,p 0x1528e610728f34518828c2),(2,p 0x1520e60e728d2c418820c2),(2,p 0x78e730b1c318818c2),(1,p 0x739c2108)] [])
theorem t155140_ok : checkTreeNode 11 72 12 [1,4,0,0,2,6,0,7,3,9] [11] [] t155140 = true := by
  decide +kernel
def t155139 : CertTree := (.advance 7 9 t186407)
theorem t155139_ok : checkTreeNode 11 72 12 [1,4,0,6,2,0,11,9,3,7] [] [] t155139 = true := by
  dsimp only [t155139, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t186407_ok]
  decide +kernel
def t155138 : CertTree := (.conflictDup 3 6 7 10)
theorem t155138_ok : checkTreeNode 11 72 12 [1,4,0,6,2,11,0,9,3,7] [] [] t155138 = true := by
  decide +kernel
def t155137 : CertTree := (.conflictDup 2 5 7 10)
theorem t155137_ok : checkTreeNode 11 72 12 [1,4,11,6,2,0,0,9,3,7] [] [] t155137 = true := by
  decide +kernel
def t155136 : CertTree := (.dual 30 [(1,p 0x15548314398834518828c2),(2,p 0x1544731431882c418820c2),(2,p 0x79e318a1c318818c2),(1,p 0x1e318c)] [])
theorem t155136_ok : checkTreeNode 11 72 12 [1,4,0,6,2,0,0,9,3,7] [11] [] t155136 = true := by
  decide +kernel
def t155135 : CertTree := (.branch false t186404 [(2,t186405),(5,t186406)])
theorem t155135_ok : checkTreeNode 11 72 12 [1,4,0,6,2,0,9,11,3,7] [] [] t155135 = true := by
  dsimp only [t155135, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t186404_ok,t186405_ok,t186406_ok]
  decide +kernel
def t155134 : CertTree := (.branch false t186401 [(2,t186402),(7,t186403)])
theorem t155134_ok : checkTreeNode 11 72 12 [1,4,0,6,2,11,9,0,3,7] [] [] t155134 = true := by
  dsimp only [t155134, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t186401_ok,t186402_ok,t186403_ok]
  decide +kernel
def t155133 : CertTree := (.dual 6 [(1,p 0x2a520e3c73143988)] [])
theorem t155133_ok : checkTreeNode 11 72 12 [1,4,11,6,2,0,9,0,3,7] [] [] t155133 = true := by
  decide +kernel
def t155132 : CertTree := (.dual 9 [(1,p 0x2a520e3c731439882c518828c2)] [])
theorem t155132_ok : checkTreeNode 11 72 12 [1,4,0,6,2,0,9,0,3,7] [11] [] t155132 = true := by
  decide +kernel
def t155131 : CertTree := (.branch false t186397 [(2,t186398),(6,t186399),(7,t186400)])
theorem t155131_ok : checkTreeNode 11 72 12 [1,4,0,6,2,9,0,0,3,7] [] [] t155131 = true := by
  dsimp only [t155131, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t186397_ok,t186398_ok,t186399_ok,t186400_ok]
  decide +kernel
def t155130 : CertTree := (.advance 8 10 t186396)
theorem t155130_ok : checkTreeNode 11 72 12 [1,4,0,6,2,0,11,7,3,9] [] [] t155130 = true := by
  dsimp only [t155130, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t186396_ok]
  decide +kernel
def t155129 : CertTree := (.conflictDup 3 6 7 10)
theorem t155129_ok : checkTreeNode 11 72 12 [1,4,0,6,2,11,0,7,3,9] [] [] t155129 = true := by
  decide +kernel
def t155128 : CertTree := (.conflictDup 2 5 7 10)
theorem t155128_ok : checkTreeNode 11 72 12 [1,4,11,6,2,0,0,7,3,9] [] [] t155128 = true := by
  decide +kernel
def t155127 : CertTree := (.dual 30 [(1,p 0x15548314398834518828c2),(2,p 0x1544731431882c418820c2),(2,p 0x79e318a1c318818c2),(1,p 0x1e318c)] [])
theorem t155127_ok : checkTreeNode 11 72 12 [1,4,0,6,2,0,0,7,3,9] [11] [] t155127 = true := by
  decide +kernel
def t155126 : CertTree := (.conflictDup 4 6 7 9)
theorem t155126_ok : checkTreeNode 11 72 12 [1,4,0,6,2,11,7,10,3,9] [] [] t155126 = true := by
  decide +kernel
def t155125 : CertTree := (.conflictDup 0 4 7 10)
theorem t155125_ok : checkTreeNode 11 72 12 [1,4,11,6,2,0,7,10,3,9] [] [] t155125 = true := by
  decide +kernel
def t155124 : CertTree := (.dual 30 [(1,p 0x548314398834518828c2),(2,p 0x44731431882c418820c2),(2,p 0x1e318a1c318818c2),(1,p 0x318c)] [])
theorem t155124_ok : checkTreeNode 11 72 12 [1,4,0,6,2,0,7,10,3,9] [11] [] t155124 = true := by
  decide +kernel
def t117626 : CertTree := (.branch false t155162 [(2,t155163),(3,t155164),(5,t155165)])
theorem t117626_ok : checkTreeNode 11 72 11 [1,4,0,0,2,0,8,6,3,7] [] [] t117626 = true := by
  dsimp only [t117626, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t155162_ok,t155163_ok,t155164_ok,t155165_ok]
  decide +kernel
def t117625 : CertTree := (.conflictDup 5 7 7 10)
theorem t117625_ok : checkTreeNode 11 72 11 [1,4,0,0,2,10,7,6,3,8] [] [] t117625 = true := by
  decide +kernel
def t117624 : CertTree := (.advance 8 10 t155161)
theorem t117624_ok : checkTreeNode 11 72 11 [1,4,0,10,2,0,7,6,3,8] [] [] t117624 = true := by
  dsimp only [t117624, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t155161_ok]
  decide +kernel
def t117623 : CertTree := (.dual 4 [(1,p 0x3c63142908),(1,p 0x63182908)] [])
theorem t117623_ok : checkTreeNode 11 72 11 [1,4,10,0,2,0,7,6,3,8] [] [] t117623 = true := by
  decide +kernel
def t117622 : CertTree := (.dual 30 [(1,p 0xa90628f34518828c2),(2,p 0x88e628d2c418820c2),(2,p 0x78c628b1c318818c2),(1,p 0x63182108)] [])
theorem t117622_ok : checkTreeNode 11 72 11 [1,4,0,0,2,0,7,6,3,8] [10] [] t117622 = true := by
  decide +kernel
def t117621 : CertTree := (.advance 4 6 t155160)
theorem t117621_ok : checkTreeNode 11 72 11 [1,4,8,0,2,9,6,0,3,7] [] [] t117621 = true := by
  dsimp only [t117621, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t155160_ok]
  decide +kernel
def t117620 : CertTree := (.conflictDup 5 7 7 9)
theorem t117620_ok : checkTreeNode 11 72 11 [1,4,0,0,2,7,6,10,3,8] [] [] t117620 = true := by
  decide +kernel
def t117619 : CertTree := (.advance 8 10 t155159)
theorem t117619_ok : checkTreeNode 11 72 11 [1,4,0,10,2,7,6,0,3,8] [] [] t117619 = true := by
  dsimp only [t117619, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t155159_ok]
  decide +kernel
def t117618 : CertTree := (.conflictDup 0 3 4 7)
theorem t117618_ok : checkTreeNode 11 72 11 [1,4,10,0,2,7,6,0,3,8] [] [] t117618 = true := by
  decide +kernel
def t117617 : CertTree := (.dual 30 [(1,p 0x2a520e290610828f34518828c2),(2,p 0x15290710830d2c418820c2),(2,p 0x14840b1c318818c2),(1,p 0x2108)] [])
theorem t117617_ok : checkTreeNode 11 72 11 [1,4,0,0,2,7,6,0,3,8] [10] [] t117617 = true := by
  decide +kernel
def t117616 : CertTree := (.advance 8 10 t155158)
theorem t117616_ok : checkTreeNode 11 72 11 [1,4,0,7,2,0,6,10,3,8] [] [] t117616 = true := by
  dsimp only [t117616, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t155158_ok]
  decide +kernel
def t117615 : CertTree := (.advance 8 10 t155157)
theorem t117615_ok : checkTreeNode 11 72 11 [1,4,0,7,2,10,6,0,3,8] [] [] t117615 = true := by
  dsimp only [t117615, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t155157_ok]
  decide +kernel
def t117614 : CertTree := (.dual 6 [(1,p 0x54a41c78e62863103186)] [])
theorem t117614_ok : checkTreeNode 11 72 11 [1,4,10,7,2,0,6,0,3,8] [] [] t117614 = true := by
  decide +kernel
def t117613 : CertTree := (.dual 30 [(1,p 0x2a520e548314398834518828c2),(2,p 0x2a520e44731431882c418820c2),(2,p 0x29081e318a1c318818c2),(1,p 0x318c)] [])
theorem t117613_ok : checkTreeNode 11 72 11 [1,4,0,7,2,0,6,0,3,8] [10] [] t117613 = true := by
  decide +kernel
def t117612 : CertTree := (.branch false t155153 [(2,t155154),(3,t155155),(6,t155156)])
theorem t117612_ok : checkTreeNode 11 72 11 [1,4,0,0,2,6,0,9,3,7] [] [] t117612 = true := by
  dsimp only [t117612, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t155153_ok,t155154_ok,t155155_ok,t155156_ok]
  decide +kernel
def t117611 : CertTree := (.branch false t155149 [(2,t155150),(3,t155151),(7,t155152)])
theorem t117611_ok : checkTreeNode 11 72 11 [1,4,0,0,2,6,9,0,3,7] [] [] t117611 = true := by
  dsimp only [t117611, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t155149_ok,t155150_ok,t155151_ok,t155152_ok]
  decide +kernel
def t117610 : CertTree := (.advance 3 5 t155148)
theorem t117610_ok : checkTreeNode 11 72 11 [1,4,0,9,2,6,0,0,3,7] [] [] t117610 = true := by
  dsimp only [t117610, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t155148_ok]
  decide +kernel
def t117609 : CertTree := (.branch false t155144 [(3,t155145),(6,t155146),(7,t155147)])
theorem t117609_ok : checkTreeNode 11 72 11 [1,4,9,0,2,6,0,0,3,7] [] [] t117609 = true := by
  dsimp only [t117609, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t155144_ok,t155145_ok,t155146_ok,t155147_ok]
  decide +kernel
def t117608 : CertTree := (.branch false t155140 [(2,t155141),(3,t155142),(6,t155143)])
theorem t117608_ok : checkTreeNode 11 72 11 [1,4,0,0,2,6,0,7,3,9] [] [] t117608 = true := by
  dsimp only [t117608, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t155140_ok,t155141_ok,t155142_ok,t155143_ok]
  decide +kernel
def t117607 : CertTree := (.conflictDup 5 7 7 9)
theorem t117607_ok : checkTreeNode 11 72 11 [1,4,0,0,2,6,7,10,3,9] [] [] t117607 = true := by
  decide +kernel
def t117606 : CertTree := (.conflictDup 3 5 8 10)
theorem t117606_ok : checkTreeNode 11 72 11 [1,4,0,10,2,6,7,0,3,9] [] [] t117606 = true := by
  decide +kernel
def t117605 : CertTree := (.conflictDup 0 3 4 7)
theorem t117605_ok : checkTreeNode 11 72 11 [1,4,10,0,2,6,7,0,3,9] [] [] t117605 = true := by
  decide +kernel
def t117604 : CertTree := (.dual 30 [(1,p 0x2a520e290610828f34518828c2),(2,p 0x15290710830d2c418820c2),(2,p 0x14840b1c318818c2),(1,p 0x2108)] [])
theorem t117604_ok : checkTreeNode 11 72 11 [1,4,0,0,2,6,7,0,3,9] [10] [] t117604 = true := by
  decide +kernel
def t117603 : CertTree := (.branch false t155136 [(2,t155137),(5,t155138),(6,t155139)])
theorem t117603_ok : checkTreeNode 11 72 11 [1,4,0,6,2,0,0,9,3,7] [] [] t117603 = true := by
  dsimp only [t117603, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t155136_ok,t155137_ok,t155138_ok,t155139_ok]
  decide +kernel
def t117602 : CertTree := (.branch false t155132 [(2,t155133),(5,t155134),(7,t155135)])
theorem t117602_ok : checkTreeNode 11 72 11 [1,4,0,6,2,0,9,0,3,7] [] [] t117602 = true := by
  dsimp only [t117602, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t155132_ok,t155133_ok,t155134_ok,t155135_ok]
  decide +kernel
def t117601 : CertTree := (.advance 4 6 t155131)
theorem t117601_ok : checkTreeNode 11 72 11 [1,4,0,6,2,9,0,0,3,7] [] [] t117601 = true := by
  dsimp only [t117601, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t155131_ok]
  decide +kernel
def t117600 : CertTree := (.branch false t155127 [(2,t155128),(5,t155129),(6,t155130)])
theorem t117600_ok : checkTreeNode 11 72 11 [1,4,0,6,2,0,0,7,3,9] [] [] t117600 = true := by
  dsimp only [t117600, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t155127_ok,t155128_ok,t155129_ok,t155130_ok]
  decide +kernel
def t117599 : CertTree := (.branch false t155124 [(2,t155125),(5,t155126)])
theorem t117599_ok : checkTreeNode 11 72 11 [1,4,0,6,2,0,7,10,3,9] [] [] t117599 = true := by
  dsimp only [t117599, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t155124_ok,t155125_ok,t155126_ok]
  decide +kernel
def t117598 : CertTree := (.conflictDup 4 6 8 10)
theorem t117598_ok : checkTreeNode 11 72 11 [1,4,0,6,2,10,7,0,3,9] [] [] t117598 = true := by
  decide +kernel
def t117597 : CertTree := (.dual 8 [(1,p 0x54a41c78e62873103186),(1,p 0x8420318c)] [])
theorem t117597_ok : checkTreeNode 11 72 11 [1,4,10,6,2,0,7,0,3,9] [] [] t117597 = true := by
  decide +kernel
def t117596 : CertTree := (.dual 30 [(1,p 0x2a520e548314398834518828c2),(2,p 0x2a520e44731431882c418820c2),(2,p 0x29081e318a1c318818c2),(1,p 0x318c)] [])
theorem t117596_ok : checkTreeNode 11 72 11 [1,4,0,6,2,0,7,0,3,9] [10] [] t117596 = true := by
  decide +kernel
def t79183 : CertTree := (.advance 8 10 t117626)
theorem t79183_ok : checkTreeNode 11 72 10 [1,4,0,0,2,0,8,6,3,7] [] [] t79183 = true := by
  dsimp only [t79183, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t117626_ok]
  decide +kernel
def t79182 : CertTree := (.branch false t117622 [(2,t117623),(3,t117624),(5,t117625)])
theorem t79182_ok : checkTreeNode 11 72 10 [1,4,0,0,2,0,7,6,3,8] [] [] t79182 = true := by
  dsimp only [t79182, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t117622_ok,t117623_ok,t117624_ok,t117625_ok]
  decide +kernel
def t79181 : CertTree := (.conflictDup 4 6 7 9)
theorem t79181_ok : checkTreeNode 11 72 10 [1,4,0,0,2,9,6,8,3,7] [] [] t79181 = true := by
  decide +kernel
def t79180 : CertTree := (.conflictDup 3 5 7 9)
theorem t79180_ok : checkTreeNode 11 72 10 [1,4,0,9,2,0,6,8,3,7] [] [] t79180 = true := by
  decide +kernel
def t79179 : CertTree := (.conflictDup 0 3 6 8)
theorem t79179_ok : checkTreeNode 11 72 10 [1,4,9,0,2,0,6,8,3,7] [] [] t79179 = true := by
  decide +kernel
def t79178 : CertTree := (.dual 30 [(1,p 0xa90628f34518828c2),(2,p 0x88e628d2c418820c2),(2,p 0x78c628b1c318818c2),(1,p 0x63182108)] [])
theorem t79178_ok : checkTreeNode 11 72 10 [1,4,0,0,2,0,6,8,3,7] [9] [] t79178 = true := by
  decide +kernel
def t79177 : CertTree := (.conflictDup 1 3 7 9)
theorem t79177_ok : checkTreeNode 11 72 10 [1,4,8,0,2,0,6,9,3,7] [] [] t79177 = true := by
  decide +kernel
def t79176 : CertTree := (.advance 8 10 t117621)
theorem t79176_ok : checkTreeNode 11 72 10 [1,4,8,0,2,9,6,0,3,7] [] [] t79176 = true := by
  dsimp only [t79176, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t117621_ok]
  decide +kernel
def t79175 : CertTree := (.dual 6 [(1,p 0x2a520e3c73143988)] [])
theorem t79175_ok : checkTreeNode 11 72 10 [1,4,8,9,2,0,6,0,3,7] [] [] t79175 = true := by
  decide +kernel
def t79174 : CertTree := (.dual 30 [(1,p 0x2a520e54831478c41852082902),(2,p 0x2a520e44731468a41842082102),(2,p 0x52103c63142908),(1,p 0x63182108)] [])
theorem t79174_ok : checkTreeNode 11 72 10 [1,4,8,0,2,0,6,0,3,7] [9] [] t79174 = true := by
  decide +kernel
def t79173 : CertTree := (.conflictDup 4 6 8 10)
theorem t79173_ok : checkTreeNode 11 72 10 [1,4,0,0,2,9,6,7,3,8] [] [] t79173 = true := by
  decide +kernel
def t79172 : CertTree := (.conflictDup 3 5 8 10)
theorem t79172_ok : checkTreeNode 11 72 10 [1,4,0,9,2,0,6,7,3,8] [] [] t79172 = true := by
  decide +kernel
def t79171 : CertTree := (.conflictDup 1 3 6 8)
theorem t79171_ok : checkTreeNode 11 72 10 [1,4,9,0,2,0,6,7,3,8] [] [] t79171 = true := by
  decide +kernel
def t79170 : CertTree := (.dual 30 [(1,p 0xa90628f34518828c2),(2,p 0x88e628d2c418820c2),(2,p 0x78c628b1c318818c2),(1,p 0x63182108)] [])
theorem t79170_ok : checkTreeNode 11 72 10 [1,4,0,0,2,0,6,7,3,8] [9] [] t79170 = true := by
  decide +kernel
def t79169 : CertTree := (.branch false t117617 [(2,t117618),(3,t117619),(7,t117620)])
theorem t79169_ok : checkTreeNode 11 72 10 [1,4,0,0,2,7,6,0,3,8] [] [] t79169 = true := by
  dsimp only [t79169, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t117617_ok,t117618_ok,t117619_ok,t117620_ok]
  decide +kernel
def t79168 : CertTree := (.branch false t117613 [(2,t117614),(5,t117615),(7,t117616)])
theorem t79168_ok : checkTreeNode 11 72 10 [1,4,0,7,2,0,6,0,3,8] [] [] t79168 = true := by
  dsimp only [t79168, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t117613_ok,t117614_ok,t117615_ok,t117616_ok]
  decide +kernel
def t79167 : CertTree := (.advance 8 10 t117612)
theorem t79167_ok : checkTreeNode 11 72 10 [1,4,0,0,2,6,0,9,3,7] [] [] t79167 = true := by
  dsimp only [t79167, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t117612_ok]
  decide +kernel
def t79166 : CertTree := (.advance 8 10 t117611)
theorem t79166_ok : checkTreeNode 11 72 10 [1,4,0,0,2,6,9,0,3,7] [] [] t79166 = true := by
  dsimp only [t79166, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t117611_ok]
  decide +kernel
def t79165 : CertTree := (.advance 8 10 t117610)
theorem t79165_ok : checkTreeNode 11 72 10 [1,4,0,9,2,6,0,0,3,7] [] [] t79165 = true := by
  dsimp only [t79165, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t117610_ok]
  decide +kernel
def t79164 : CertTree := (.advance 8 10 t117609)
theorem t79164_ok : checkTreeNode 11 72 10 [1,4,9,0,2,6,0,0,3,7] [] [] t79164 = true := by
  dsimp only [t79164, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t117609_ok]
  decide +kernel
def t79163 : CertTree := (.dual 30 [(1,p 0x55528e610728f34518828c2),(2,p 0x55520e60e728d2c418820c2),(2,p 0x2a78e730b1c318818c2),(1,p 0x739c2108)] [])
theorem t79163_ok : checkTreeNode 11 72 10 [1,4,0,0,2,6,0,0,3,7] [9] [] t79163 = true := by
  decide +kernel
def t79162 : CertTree := (.advance 7 9 t117608)
theorem t79162_ok : checkTreeNode 11 72 10 [1,4,0,0,2,6,0,7,3,9] [] [] t79162 = true := by
  dsimp only [t79162, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t117608_ok]
  decide +kernel
def t79161 : CertTree := (.dual 30 [(1,p 0x54a5245290294714a30f34518828c2),(2,p 0x2a5292294814a38d2c418820c2),(2,p 0x15294914a40b1c318818c2),(1,p 0x54a5242108),(9,p 0x5294)] [])
theorem t79161_ok : checkTreeNode 11 72 10 [1,4,0,0,2,6,9,7,3,0] [] [] t79161 = true := by
  decide +kernel
def t79160 : CertTree := (.dual 10 [(1,p 0xa94a48a520a92730839439c834518828c2),(6,p 0x5294)] [])
theorem t79160_ok : checkTreeNode 11 72 10 [1,4,0,9,2,6,0,7,3,0] [] [] t79160 = true := by
  decide +kernel
def t79159 : CertTree := (.dual 10003 [(435,p 0xa94a48a520992730939478c41862083102),(4348,p 0xa94a48739c2108)] [])
theorem t79159_ok : checkTreeNode 11 72 10 [1,4,9,0,2,6,0,7,3,0] [] [] t79159 = true := by
  decide +kernel
def t79158 : CertTree := (.dual 30 [(1,p 0x15294914a41528e610728f34518828c2),(2,p 0x15294914a41520e60e728d2c418820c2),(2,p 0xa94a48a52078e730b1c318818c2),(1,p 0xa94a48739c2108),(9,p 0x5294)] [])
theorem t79158_ok : checkTreeNode 11 72 10 [1,4,0,0,2,6,0,7,3,0] [9] [] t79158 = true := by
  decide +kernel
def t79157 : CertTree := (.branch false t117604 [(2,t117605),(3,t117606),(7,t117607)])
theorem t79157_ok : checkTreeNode 11 72 10 [1,4,0,0,2,6,7,0,3,9] [] [] t79157 = true := by
  dsimp only [t79157, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t117604_ok,t117605_ok,t117606_ok,t117607_ok]
  decide +kernel
def t79156 : CertTree := (.dual 30 [(1,p 0x54a5245290294714a30f34518828c2),(2,p 0x2a5292294814a38d2c418820c2),(2,p 0x15294914a40b1c318818c2),(1,p 0x54a5242108),(9,p 0x5294)] [])
theorem t79156_ok : checkTreeNode 11 72 10 [1,4,0,0,2,6,7,9,3,0] [] [] t79156 = true := by
  decide +kernel
def t79155 : CertTree := (.dual 10 [(1,p 0x54a524a94838a418420a34518828c2)] [])
theorem t79155_ok : checkTreeNode 11 72 10 [1,4,0,9,2,6,7,0,3,0] [] [] t79155 = true := by
  decide +kernel
def t79154 : CertTree := (.conflictDup 1 3 5 7)
theorem t79154_ok : checkTreeNode 11 72 10 [1,4,9,0,2,6,7,0,3,0] [] [] t79154 = true := by
  decide +kernel
def t79153 : CertTree := (.dual 30 [(1,p 0x1529492a520e290610828f34518828c2),(2,p 0xa94a495290710830d2c418820c2),(2,p 0x15294914840b1c318818c2),(1,p 0x54a5242108),(9,p 0x5294)] [])
theorem t79153_ok : checkTreeNode 11 72 10 [1,4,0,0,2,6,7,0,3,0] [9] [] t79153 = true := by
  decide +kernel
def t79152 : CertTree := (.advance 8 10 t117603)
theorem t79152_ok : checkTreeNode 11 72 10 [1,4,0,6,2,0,0,9,3,7] [] [] t79152 = true := by
  dsimp only [t79152, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t117603_ok]
  decide +kernel
def t79151 : CertTree := (.advance 8 10 t117602)
theorem t79151_ok : checkTreeNode 11 72 10 [1,4,0,6,2,0,9,0,3,7] [] [] t79151 = true := by
  dsimp only [t79151, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t117602_ok]
  decide +kernel
def t79150 : CertTree := (.advance 8 10 t117601)
theorem t79150_ok : checkTreeNode 11 72 10 [1,4,0,6,2,9,0,0,3,7] [] [] t79150 = true := by
  dsimp only [t79150, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t117601_ok]
  decide +kernel
def t79149 : CertTree := (.dual 10000 [(1111,p 0x5533c63143188),(2222,p 0x99e318c),(3334,p 0x1e318c)] [])
theorem t79149_ok : checkTreeNode 11 72 10 [1,4,9,6,2,0,0,0,3,7] [] [] t79149 = true := by
  decide +kernel
def t79148 : CertTree := (.dual 30 [(1,p 0x555548314398834518828c2),(2,p 0x55544731431882c418820c2),(2,p 0x2a79e318a1c318818c2),(1,p 0x1e318c)] [])
theorem t79148_ok : checkTreeNode 11 72 10 [1,4,0,6,2,0,0,0,3,7] [9] [] t79148 = true := by
  decide +kernel
def t79147 : CertTree := (.advance 7 9 t117600)
theorem t79147_ok : checkTreeNode 11 72 10 [1,4,0,6,2,0,0,7,3,9] [] [] t79147 = true := by
  dsimp only [t79147, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t117600_ok]
  decide +kernel
def t79146 : CertTree := (.dual 10003 [(526,p 0xa94a48a520528e4c9314418834518828c2),(527,p 0xa94a48a520528e44731439882c518828c2)] [])
theorem t79146_ok : checkTreeNode 11 72 10 [1,4,0,6,2,0,9,7,3,0] [] [] t79146 = true := by
  decide +kernel
def t79145 : CertTree := (.dual 10 [(1,p 0xa94a48a520a92730839439c834518828c2),(6,p 0x5294)] [])
theorem t79145_ok : checkTreeNode 11 72 10 [1,4,0,6,2,9,0,7,3,0] [] [] t79145 = true := by
  decide +kernel
def t79144 : CertTree := (.dual 30 [(1,p 0x2a529229482aa9062873103186),(2,p 0x15294914a4154473143188),(2,p 0xa94a48a52079e318a),(1,p 0x1529491e318c),(9,p 0x5294)] [])
theorem t79144_ok : checkTreeNode 11 72 10 [1,4,9,6,2,0,0,7,3,0] [] [] t79144 = true := by
  decide +kernel
def t79143 : CertTree := (.dual 30 [(1,p 0x15294914a415548314398834518828c2),(2,p 0x15294914a41544731431882c418820c2),(2,p 0xa94a48a52079e318a1c318818c2),(1,p 0x1529491e318c),(9,p 0x5294)] [])
theorem t79143_ok : checkTreeNode 11 72 10 [1,4,0,6,2,0,0,7,3,0] [9] [] t79143 = true := by
  decide +kernel
def t79142 : CertTree := (.branch false t117596 [(2,t117597),(5,t117598),(7,t117599)])
theorem t79142_ok : checkTreeNode 11 72 10 [1,4,0,6,2,0,7,0,3,9] [] [] t79142 = true := by
  dsimp only [t79142, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t117596_ok,t117597_ok,t117598_ok,t117599_ok]
  decide +kernel
def t79141 : CertTree := (.dual 10003 [(526,p 0xa94a48a520528e4c9314418834518828c2),(527,p 0xa94a48a520528e44731439882c518828c2)] [])
theorem t79141_ok : checkTreeNode 11 72 10 [1,4,0,6,2,0,7,9,3,0] [] [] t79141 = true := by
  decide +kernel
def t79140 : CertTree := (.dual 10002 [(370,p 0xa94a4952907128308414420834618830c2),(618,p 0x2a529254a41c420c2c518828c2),(308,p 0x54a5244a10),(741,p 0x54a5244210),(617,p 0xa5284210),(679,p 0x5294)] [])
theorem t79140_ok : checkTreeNode 11 72 10 [1,4,0,6,2,9,7,0,3,0] [] [] t79140 = true := by
  decide +kernel
def t79139 : CertTree := (.dual 30 [(1,p 0x2a529254a41ca9062873103186),(2,p 0x1529492a520e4473143188),(2,p 0x2a529229081e318a),(1,p 0x54a524318c),(9,p 0x5294)] [])
theorem t79139_ok : checkTreeNode 11 72 10 [1,4,9,6,2,0,7,0,3,0] [] [] t79139 = true := by
  decide +kernel
def t79138 : CertTree := (.dual 30 [(1,p 0x1529492a520e548314398834518828c2),(2,p 0x1529492a520e44731431882c418820c2),(2,p 0x2a529229081e318a1c318818c2),(1,p 0x54a524318c),(9,p 0x5294)] [])
theorem t79138_ok : checkTreeNode 11 72 10 [1,4,0,6,2,0,7,0,3,0] [9] [] t79138 = true := by
  decide +kernel
def t45772 : CertTree := (.advance 7 9 t79183)
theorem t45772_ok : checkTreeNode 11 72 9 [1,4,0,0,2,0,8,6,3,7] [] [] t45772 = true := by
  dsimp only [t45772, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t79183_ok]
  decide +kernel
def t45771 : CertTree := (.conflictDup 4 6 8 10)
theorem t45771_ok : checkTreeNode 11 72 9 [1,4,0,0,2,8,0,6,3,7] [] [] t45771 = true := by
  decide +kernel
def t45770 : CertTree := (.conflictDup 3 5 8 10)
theorem t45770_ok : checkTreeNode 11 72 9 [1,4,0,8,2,0,0,6,3,7] [] [] t45770 = true := by
  decide +kernel
def t45769 : CertTree := (.dual 10004 [(455,p 0x154c931468c41852082902),(2727,p 0x113463142908)] [])
theorem t45769_ok : checkTreeNode 11 72 9 [1,4,8,0,2,0,0,6,3,7] [] [] t45769 = true := by
  decide +kernel
def t45768 : CertTree := (.dual 30 [(1,p 0x2aa90628f34518828c2),(2,p 0x2a88e628d2c418820c2),(2,p 0x1e78c628b1c318818c2),(1,p 0x3c63182108)] [])
theorem t45768_ok : checkTreeNode 11 72 9 [1,4,0,0,2,0,0,6,3,7] [8] [] t45768 = true := by
  decide +kernel
def t45767 : CertTree := (.advance 7 9 t79182)
theorem t45767_ok : checkTreeNode 11 72 9 [1,4,0,0,2,0,7,6,3,8] [] [] t45767 = true := by
  dsimp only [t45767, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t79182_ok]
  decide +kernel
def t45766 : CertTree := (.dual 30 [(1,p 0x54a5245290294714a30f34518828c2),(2,p 0x2a5292294814a38d2c418820c2),(2,p 0x15294914a40b1c318818c2),(1,p 0x54a5242108),(9,p 0x5294)] [])
theorem t45766_ok : checkTreeNode 11 72 9 [1,4,0,0,2,8,7,6,3,0] [] [] t45766 = true := by
  decide +kernel
def t45765 : CertTree := (.dual 10000 [(1111,p 0xa94a48a520528e4c831439882c518828c2),(5556,p 0x5294)] [])
theorem t45765_ok : checkTreeNode 11 72 9 [1,4,0,8,2,0,7,6,3,0] [] [] t45765 = true := by
  decide +kernel
def t45764 : CertTree := (.conflictDup 0 3 6 8)
theorem t45764_ok : checkTreeNode 11 72 9 [1,4,8,0,2,0,7,6,3,0] [] [] t45764 = true := by
  decide +kernel
def t45763 : CertTree := (.dual 30 [(1,p 0x15294914a40a51ca90628f34518828c2),(2,p 0x15294914a40a51c88e628d2c418820c2),(2,p 0xa94a48a52078c628b1c318818c2),(1,p 0xa94a4863182108),(9,p 0x5294)] [])
theorem t45763_ok : checkTreeNode 11 72 9 [1,4,0,0,2,0,7,6,3,0] [8] [] t45763 = true := by
  decide +kernel
def t45762 : CertTree := (.branch false t79178 [(2,t79179),(3,t79180),(5,t79181)])
theorem t45762_ok : checkTreeNode 11 72 9 [1,4,0,0,2,0,6,8,3,7] [] [] t45762 = true := by
  dsimp only [t45762, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t79178_ok,t79179_ok,t79180_ok,t79181_ok]
  decide +kernel
def t45761 : CertTree := (.conflictDup 4 6 8 10)
theorem t45761_ok : checkTreeNode 11 72 9 [1,4,0,0,2,8,6,0,3,7] [] [] t45761 = true := by
  decide +kernel
def t45760 : CertTree := (.conflictDup 3 5 8 10)
theorem t45760_ok : checkTreeNode 11 72 9 [1,4,0,8,2,0,6,0,3,7] [] [] t45760 = true := by
  decide +kernel
def t45759 : CertTree := (.branch false t79174 [(3,t79175),(5,t79176),(7,t79177)])
theorem t45759_ok : checkTreeNode 11 72 9 [1,4,8,0,2,0,6,0,3,7] [] [] t45759 = true := by
  dsimp only [t45759, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t79174_ok,t79175_ok,t79176_ok,t79177_ok]
  decide +kernel
def t45758 : CertTree := (.dual 30 [(1,p 0x54a41ca90628f34518828c2),(2,p 0x54a41c88e628d2c418820c2),(2,p 0xa42078c628b1c318818c2),(1,p 0x63182108)] [])
theorem t45758_ok : checkTreeNode 11 72 9 [1,4,0,0,2,0,6,0,3,7] [8] [] t45758 = true := by
  decide +kernel
def t45757 : CertTree := (.branch false t79170 [(2,t79171),(3,t79172),(5,t79173)])
theorem t45757_ok : checkTreeNode 11 72 9 [1,4,0,0,2,0,6,7,3,8] [] [] t45757 = true := by
  dsimp only [t45757, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t79170_ok,t79171_ok,t79172_ok,t79173_ok]
  decide +kernel
def t45756 : CertTree := (.conflictDup 4 6 7 9)
theorem t45756_ok : checkTreeNode 11 72 9 [1,4,0,0,2,8,6,7,3,0] [] [] t45756 = true := by
  decide +kernel
def t45755 : CertTree := (.conflictDup 3 5 7 9)
theorem t45755_ok : checkTreeNode 11 72 9 [1,4,0,8,2,0,6,7,3,0] [] [] t45755 = true := by
  decide +kernel
def t45754 : CertTree := (.conflictDup 0 3 6 8)
theorem t45754_ok : checkTreeNode 11 72 9 [1,4,8,0,2,0,6,7,3,0] [] [] t45754 = true := by
  decide +kernel
def t45753 : CertTree := (.dual 30 [(1,p 0x15294914a40a51ca90628f34518828c2),(2,p 0x15294914a40a51c88e628d2c418820c2),(2,p 0xa94a48a52078c628b1c318818c2),(1,p 0xa94a4863182108),(9,p 0x5294)] [])
theorem t45753_ok : checkTreeNode 11 72 9 [1,4,0,0,2,0,6,7,3,0] [8] [] t45753 = true := by
  decide +kernel
def t45752 : CertTree := (.advance 4 6 t79169)
theorem t45752_ok : checkTreeNode 11 72 9 [1,4,0,0,2,7,6,0,3,8] [] [] t45752 = true := by
  dsimp only [t45752, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t79169_ok]
  decide +kernel
def t45751 : CertTree := (.dual 30 [(1,p 0x54a5245290294714a30f34518828c2),(2,p 0x2a5292294814a38d2c418820c2),(2,p 0x15294914a40b1c318818c2),(1,p 0x54a5242108),(9,p 0x5294)] [])
theorem t45751_ok : checkTreeNode 11 72 9 [1,4,0,0,2,7,6,8,3,0] [] [] t45751 = true := by
  decide +kernel
def t45750 : CertTree := (.dual 13 [(1,p 0xa94a49529071483094144a083c618830c2)] [])
theorem t45750_ok : checkTreeNode 11 72 9 [1,4,0,8,2,7,6,0,3,0] [] [] t45750 = true := by
  decide +kernel
def t45749 : CertTree := (.conflictDup 0 3 5 7)
theorem t45749_ok : checkTreeNode 11 72 9 [1,4,8,0,2,7,6,0,3,0] [] [] t45749 = true := by
  decide +kernel
def t45748 : CertTree := (.dual 30 [(1,p 0x1529492a520e290610828f34518828c2),(2,p 0xa94a495290710830d2c418820c2),(2,p 0x15294914840b1c318818c2),(1,p 0x54a5242108),(9,p 0x5294)] [])
theorem t45748_ok : checkTreeNode 11 72 9 [1,4,0,0,2,7,6,0,3,0] [8] [] t45748 = true := by
  decide +kernel
def t45747 : CertTree := (.advance 3 5 t79168)
theorem t45747_ok : checkTreeNode 11 72 9 [1,4,0,7,2,0,6,0,3,8] [] [] t45747 = true := by
  dsimp only [t45747, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t79168_ok]
  decide +kernel
def t45746 : CertTree := (.dual 10000 [(1111,p 0xa94a48a520528e4c831439882c518828c2),(5556,p 0x5294)] [])
theorem t45746_ok : checkTreeNode 11 72 9 [1,4,0,7,2,0,6,8,3,0] [] [] t45746 = true := by
  decide +kernel
def t45745 : CertTree := (.dual 13 [(1,p 0xa94a49529071483094144a083c618830c2)] [])
theorem t45745_ok : checkTreeNode 11 72 9 [1,4,0,7,2,8,6,0,3,0] [] [] t45745 = true := by
  decide +kernel
def t45744 : CertTree := (.dual 30 [(1,p 0x2a529254a41ca9062873103186),(2,p 0x1529492a520e4473143188),(2,p 0x2a529229081e318a),(1,p 0x54a524318c),(9,p 0x5294)] [])
theorem t45744_ok : checkTreeNode 11 72 9 [1,4,8,7,2,0,6,0,3,0] [] [] t45744 = true := by
  decide +kernel
def t45743 : CertTree := (.dual 30 [(1,p 0x1529492a520e548314398834518828c2),(2,p 0x1529492a520e44731431882c418820c2),(2,p 0x2a529229081e318a1c318818c2),(1,p 0x54a524318c),(9,p 0x5294)] [])
theorem t45743_ok : checkTreeNode 11 72 9 [1,4,0,7,2,0,6,0,3,0] [8] [] t45743 = true := by
  decide +kernel
def t45742 : CertTree := (.conflictDup 1 3 8 10)
theorem t45742_ok : checkTreeNode 11 72 9 [1,4,7,0,2,0,6,0,3,8] [] [] t45742 = true := by
  decide +kernel
def t45741 : CertTree := (.conflictDup 1 3 7 9)
theorem t45741_ok : checkTreeNode 11 72 9 [1,4,7,0,2,0,6,8,3,0] [] [] t45741 = true := by
  decide +kernel
def t45740 : CertTree := (.dual 4 [(1,p 0xa94a4932107162106),(1,p 0xa94a4884202108)] [])
theorem t45740_ok : checkTreeNode 11 72 9 [1,4,7,0,2,8,6,0,3,0] [] [] t45740 = true := by
  decide +kernel
def t45739 : CertTree := (.dual 30 [(1,p 0x2a529254a41ca9062873103186),(2,p 0x1529492a520e4473143188),(2,p 0x2a529229081e318a),(1,p 0x54a524318c),(9,p 0x5294)] [])
theorem t45739_ok : checkTreeNode 11 72 9 [1,4,7,8,2,0,6,0,3,0] [] [] t45739 = true := by
  decide +kernel
def t45738 : CertTree := (.dual 30 [(1,p 0x1529492a520e54831478c41852082902),(2,p 0x1529492a520e44731468a41842082102),(2,p 0x54a52452103c63142908),(1,p 0xa94a4863182108),(9,p 0x5294)] [])
theorem t45738_ok : checkTreeNode 11 72 9 [1,4,7,0,2,0,6,0,3,0] [8] [] t45738 = true := by
  decide +kernel
def t45737 : CertTree := (.branch false t79163 [(2,t79164),(3,t79165),(6,t79166),(7,t79167)])
theorem t45737_ok : checkTreeNode 11 72 9 [1,4,0,0,2,6,0,0,3,7] [] [] t45737 = true := by
  dsimp only [t45737, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t79163_ok,t79164_ok,t79165_ok,t79166_ok,t79167_ok]
  decide +kernel
def t45736 : CertTree := (.branch false t79158 [(2,t79159),(3,t79160),(6,t79161),(9,t79162)])
theorem t45736_ok : checkTreeNode 11 72 9 [1,4,0,0,2,6,0,7,3,0] [] [] t45736 = true := by
  dsimp only [t45736, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t79158_ok,t79159_ok,t79160_ok,t79161_ok,t79162_ok]
  decide +kernel
def t45735 : CertTree := (.branch false t79153 [(2,t79154),(3,t79155),(7,t79156),(9,t79157)])
theorem t45735_ok : checkTreeNode 11 72 9 [1,4,0,0,2,6,7,0,3,0] [] [] t45735 = true := by
  dsimp only [t45735, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t79153_ok,t79154_ok,t79155_ok,t79156_ok,t79157_ok]
  decide +kernel
def t45734 : CertTree := (.branch false t79148 [(2,t79149),(5,t79150),(6,t79151),(7,t79152)])
theorem t45734_ok : checkTreeNode 11 72 9 [1,4,0,6,2,0,0,0,3,7] [] [] t45734 = true := by
  dsimp only [t45734, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t79148_ok,t79149_ok,t79150_ok,t79151_ok,t79152_ok]
  decide +kernel
def t45733 : CertTree := (.branch false t79143 [(2,t79144),(5,t79145),(6,t79146),(9,t79147)])
theorem t45733_ok : checkTreeNode 11 72 9 [1,4,0,6,2,0,0,7,3,0] [] [] t45733 = true := by
  dsimp only [t45733, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t79143_ok,t79144_ok,t79145_ok,t79146_ok,t79147_ok]
  decide +kernel
def t45732 : CertTree := (.branch false t79138 [(2,t79139),(5,t79140),(7,t79141),(9,t79142)])
theorem t45732_ok : checkTreeNode 11 72 9 [1,4,0,6,2,0,7,0,3,0] [] [] t45732 = true := by
  dsimp only [t45732, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t79138_ok,t79139_ok,t79140_ok,t79141_ok,t79142_ok]
  decide +kernel
def t22657 : CertTree := (.branch false t45768 [(2,t45769),(3,t45770),(5,t45771),(6,t45772)])
theorem t22657_ok : checkTreeNode 11 72 8 [1,4,0,0,2,0,0,6,3,7] [] [] t22657 = true := by
  dsimp only [t22657, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t45768_ok,t45769_ok,t45770_ok,t45771_ok,t45772_ok]
  decide +kernel
def t22656 : CertTree := (.branch false t45763 [(2,t45764),(3,t45765),(5,t45766),(9,t45767)])
theorem t22656_ok : checkTreeNode 11 72 8 [1,4,0,0,2,0,7,6,3,0] [] [] t22656 = true := by
  dsimp only [t22656, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t45763_ok,t45764_ok,t45765_ok,t45766_ok,t45767_ok]
  decide +kernel
def t22655 : CertTree := (.conflictDup 4 6 7 9)
theorem t22655_ok : checkTreeNode 11 72 8 [1,4,0,0,2,7,0,6,3,0] [] [] t22655 = true := by
  decide +kernel
def t22654 : CertTree := (.conflictDup 3 5 7 9)
theorem t22654_ok : checkTreeNode 11 72 8 [1,4,0,7,2,0,0,6,3,0] [] [] t22654 = true := by
  decide +kernel
def t22653 : CertTree := (.dual 2 [(1,p 0xa94a4913463142908)] [])
theorem t22653_ok : checkTreeNode 11 72 8 [1,4,7,0,2,0,0,6,3,0] [] [] t22653 = true := by
  decide +kernel
def t22652 : CertTree := (.dual 30 [(1,p 0x2a529229482aa90628f34518828c2),(2,p 0x2a529229482a88e628d2c418820c2),(2,p 0x2a529229481e78c628b1c318818c2),(1,p 0x2a52923c63182108),(9,p 0x5294)] [])
theorem t22652_ok : checkTreeNode 11 72 8 [1,4,0,0,2,0,0,6,3,0] [7] [] t22652 = true := by
  decide +kernel
def t22651 : CertTree := (.branch false t45758 [(2,t45759),(3,t45760),(5,t45761),(7,t45762)])
theorem t22651_ok : checkTreeNode 11 72 8 [1,4,0,0,2,0,6,0,3,7] [] [] t22651 = true := by
  dsimp only [t22651, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t45758_ok,t45759_ok,t45760_ok,t45761_ok,t45762_ok]
  decide +kernel
def t22650 : CertTree := (.branch false t45753 [(2,t45754),(3,t45755),(5,t45756),(9,t45757)])
theorem t22650_ok : checkTreeNode 11 72 8 [1,4,0,0,2,0,6,7,3,0] [] [] t22650 = true := by
  dsimp only [t22650, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t45753_ok,t45754_ok,t45755_ok,t45756_ok,t45757_ok]
  decide +kernel
def t22649 : CertTree := (.branch false t45748 [(2,t45749),(3,t45750),(7,t45751),(9,t45752)])
theorem t22649_ok : checkTreeNode 11 72 8 [1,4,0,0,2,7,6,0,3,0] [] [] t22649 = true := by
  dsimp only [t22649, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t45748_ok,t45749_ok,t45750_ok,t45751_ok,t45752_ok]
  decide +kernel
def t22648 : CertTree := (.branch false t45743 [(2,t45744),(5,t45745),(7,t45746),(9,t45747)])
theorem t22648_ok : checkTreeNode 11 72 8 [1,4,0,7,2,0,6,0,3,0] [] [] t22648 = true := by
  dsimp only [t22648, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t45743_ok,t45744_ok,t45745_ok,t45746_ok,t45747_ok]
  decide +kernel
def t22647 : CertTree := (.branch false t45738 [(3,t45739),(5,t45740),(7,t45741),(9,t45742)])
theorem t22647_ok : checkTreeNode 11 72 8 [1,4,7,0,2,0,6,0,3,0] [] [] t22647 = true := by
  dsimp only [t22647, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t45738_ok,t45739_ok,t45740_ok,t45741_ok,t45742_ok]
  decide +kernel
def t22646 : CertTree := (.dual 30 [(1,p 0x2a529254a41ca90628f34518828c2),(2,p 0x2a529254a41c88e628d2c418820c2),(2,p 0xa94a48a42078c628b1c318818c2),(1,p 0xa94a4863182108),(9,p 0x5294)] [])
theorem t22646_ok : checkTreeNode 11 72 8 [1,4,0,0,2,0,6,0,3,0] [7] [] t22646 = true := by
  decide +kernel
def t22645 : CertTree := (.advance 4 6 t45737)
theorem t22645_ok : checkTreeNode 11 72 8 [1,4,0,0,2,6,0,0,3,7] [] [] t22645 = true := by
  dsimp only [t22645, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t45737_ok]
  decide +kernel
def t22644 : CertTree := (.advance 4 6 t45736)
theorem t22644_ok : checkTreeNode 11 72 8 [1,4,0,0,2,6,0,7,3,0] [] [] t22644 = true := by
  dsimp only [t22644, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t45736_ok]
  decide +kernel
def t22643 : CertTree := (.advance 4 6 t45735)
theorem t22643_ok : checkTreeNode 11 72 8 [1,4,0,0,2,6,7,0,3,0] [] [] t22643 = true := by
  dsimp only [t22643, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t45735_ok]
  decide +kernel
def t22642 : CertTree := (.dual 9999 [(833,p 0x1529492aa92730839441c834618830c2),(1667,p 0xa5284210),(5000,p 0x5294)] [])
theorem t22642_ok : checkTreeNode 11 72 8 [1,4,0,7,2,6,0,0,3,0] [] [] t22642 = true := by
  decide +kernel
def t22641 : CertTree := (.dual 4 [(1,p 0x1529492678e73073942908),(1,p 0x2a52924c739c2908)] [])
theorem t22641_ok : checkTreeNode 11 72 8 [1,4,7,0,2,6,0,0,3,0] [] [] t22641 = true := by
  decide +kernel
def t22640 : CertTree := (.dual 30 [(1,p 0x2a529255528e610728f34518828c2),(2,p 0x2a529255520e60e728d2c418820c2),(2,p 0x1529492a78e730b1c318818c2),(1,p 0xa94a48739c2108),(9,p 0x5294)] [])
theorem t22640_ok : checkTreeNode 11 72 8 [1,4,0,0,2,6,0,0,3,0] [7] [] t22640 = true := by
  decide +kernel
def t22639 : CertTree := (.advance 3 5 t45734)
theorem t22639_ok : checkTreeNode 11 72 8 [1,4,0,6,2,0,0,0,3,7] [] [] t22639 = true := by
  dsimp only [t22639, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t45734_ok]
  decide +kernel
def t22638 : CertTree := (.advance 3 5 t45733)
theorem t22638_ok : checkTreeNode 11 72 8 [1,4,0,6,2,0,0,7,3,0] [] [] t22638 = true := by
  dsimp only [t22638, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t45733_ok]
  decide +kernel
def t22637 : CertTree := (.advance 3 5 t45732)
theorem t22637_ok : checkTreeNode 11 72 8 [1,4,0,6,2,0,7,0,3,0] [] [] t22637 = true := by
  dsimp only [t22637, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t45732_ok]
  decide +kernel
def t22636 : CertTree := (.dual 9999 [(833,p 0x1529492aa92730839441c834618830c2),(1667,p 0xa5284210),(5000,p 0x5294)] [])
theorem t22636_ok : checkTreeNode 11 72 8 [1,4,0,6,2,7,0,0,3,0] [] [] t22636 = true := by
  decide +kernel
def t22635 : CertTree := (.dual 30 [(1,p 0x54a524aaaa9062873103186),(2,p 0x2a52925554473143188),(2,p 0x1529492a79e318a),(1,p 0x1529491e318c),(9,p 0x5294)] [])
theorem t22635_ok : checkTreeNode 11 72 8 [1,4,7,6,2,0,0,0,3,0] [] [] t22635 = true := by
  decide +kernel
def t22634 : CertTree := (.dual 30 [(1,p 0x2a5292555548314398834518828c2),(2,p 0x2a529255544731431882c418820c2),(2,p 0x1529492a79e318a1c318818c2),(1,p 0x1529491e318c),(9,p 0x5294)] [])
theorem t22634_ok : checkTreeNode 11 72 8 [1,4,0,6,2,0,0,0,3,0] [7] [] t22634 = true := by
  decide +kernel
def t8688 : CertTree := (.branch false t22652 [(2,t22653),(3,t22654),(5,t22655),(6,t22656),(9,t22657)])
theorem t8688_ok : checkTreeNode 11 72 7 [1,4,0,0,2,0,0,6,3,0] [] [] t8688 = true := by
  dsimp only [t8688, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t22652_ok,t22653_ok,t22654_ok,t22655_ok,t22656_ok,t22657_ok]
  decide +kernel
def t8687 : CertTree := (.branch false t22646 [(2,t22647),(3,t22648),(5,t22649),(7,t22650),(9,t22651)])
theorem t8687_ok : checkTreeNode 11 72 7 [1,4,0,0,2,0,6,0,3,0] [] [] t8687 = true := by
  dsimp only [t8687, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t22646_ok,t22647_ok,t22648_ok,t22649_ok,t22650_ok,t22651_ok]
  decide +kernel
def t8686 : CertTree := (.branch false t22640 [(2,t22641),(3,t22642),(6,t22643),(7,t22644),(9,t22645)])
theorem t8686_ok : checkTreeNode 11 72 7 [1,4,0,0,2,6,0,0,3,0] [] [] t8686 = true := by
  dsimp only [t8686, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t22640_ok,t22641_ok,t22642_ok,t22643_ok,t22644_ok,t22645_ok]
  decide +kernel
def t8685 : CertTree := (.branch false t22634 [(2,t22635),(5,t22636),(6,t22637),(7,t22638),(9,t22639)])
theorem t8685_ok : checkTreeNode 11 72 7 [1,4,0,6,2,0,0,0,3,0] [] [] t8685 = true := by
  dsimp only [t8685, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t22634_ok,t22635_ok,t22636_ok,t22637_ok,t22638_ok,t22639_ok]
  decide +kernel
end Pure11L72
