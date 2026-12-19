import Pure11L72C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000

namespace Pure11L72
open LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge
open LeapsInBounds.Golomb
def t230433 : CertTree := (.conflictDup 1 4 7 10)
theorem t230433_ok : checkTreeNode 11 72 19 [1,8,3,13,7,10,5,18,4,2] [14] [] t230433 = true := by
  decide +kernel
def t230432 : CertTree := (.dual 30 [(1,p 0xa94838a418420a),(2,p 0x54a41c420c),(2,p 0x5210)] [])
theorem t230432_ok : checkTreeNode 11 72 19 [1,8,3,13,7,10,5,0,4,2] [18,14] [] t230432 = true := by
  decide +kernel
def t230048 : CertTree := (.conflictDup 1 4 5 8)
theorem t230048_ok : checkTreeNode 11 72 18 [1,8,3,17,7,13,5,10,4,2] [] [] t230048 = true := by
  decide +kernel
def t230047 : CertTree := (.dual 4 [(1,p 0x162906)] [])
theorem t230047_ok : checkTreeNode 11 72 18 [1,8,3,0,7,13,5,10,4,2] [17] [] t230047 = true := by
  decide +kernel
def t230046 : CertTree := (.branch false t230432 [(7,t230433)])
theorem t230046_ok : checkTreeNode 11 72 18 [1,8,3,13,7,10,5,0,4,2] [14] [] t230046 = true := by
  dsimp only [t230046, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t230432_ok,t230433_ok]
  decide +kernel
def t229105 : CertTree := (.branch false t230047 [(3,t230048)])
theorem t229105_ok : checkTreeNode 11 72 17 [1,8,3,0,7,13,5,10,4,2] [] [] t229105 = true := by
  dsimp only [t229105, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t230047_ok,t230048_ok]
  decide +kernel
def t229104 : CertTree := (.advance 4 6 t230046)
theorem t229104_ok : checkTreeNode 11 72 17 [1,8,3,13,7,10,5,0,4,2] [14] [] t229104 = true := by
  dsimp only [t229104, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t230046_ok]
  decide +kernel
def t229103 : CertTree := (.conflictDup 3 5 6 9)
theorem t229103_ok : checkTreeNode 11 72 17 [1,8,3,16,7,10,5,14,4,2] [13] [] t229103 = true := by
  decide +kernel
def t229102 : CertTree := (.dual 30 [(1,p 0x78c41852082902),(2,p 0x68a41842082102),(2,p 0x2908),(1,p 0x2108)] [])
theorem t229102_ok : checkTreeNode 11 72 17 [1,8,3,0,7,10,5,14,4,2] [16,13] [] t229102 = true := by
  decide +kernel
def t226949 : CertTree := (.conflictDup 0 4 6 9)
theorem t226949_ok : checkTreeNode 11 72 16 [1,13,3,7,12,8,15,5,4,2] [] [] t226949 = true := by
  decide +kernel
def t226948 : CertTree := (.dual 6 [(1,p 0x2a41cc)] [])
theorem t226948_ok : checkTreeNode 11 72 16 [1,13,3,7,12,8,0,5,4,2] [15] [] t226948 = true := by
  decide +kernel
def t226947 : CertTree := (.advance 7 10 t229105)
theorem t226947_ok : checkTreeNode 11 72 16 [1,8,3,0,7,13,5,10,4,2] [] [] t226947 = true := by
  dsimp only [t226947, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t229105_ok]
  decide +kernel
def t226946 : CertTree := (.advance 2 4 t229104)
theorem t226946_ok : checkTreeNode 11 72 16 [1,8,3,13,7,10,5,0,4,2] [14] [] t226946 = true := by
  dsimp only [t226946, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t229104_ok]
  decide +kernel
def t226945 : CertTree := (.branch false t229102 [(3,t229103)])
theorem t226945_ok : checkTreeNode 11 72 16 [1,8,3,0,7,10,5,14,4,2] [13] [] t226945 = true := by
  dsimp only [t226945, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t229102_ok,t229103_ok]
  decide +kernel
def t226944 : CertTree := (.conflictDup 2 4 6 8)
theorem t226944_ok : checkTreeNode 11 72 16 [1,7,3,15,12,9,5,13,4,2] [] [] t226944 = true := by
  decide +kernel
def t226943 : CertTree := (.dual 1 [] [])
theorem t226943_ok : checkTreeNode 11 72 16 [1,7,3,0,12,9,5,13,4,2] [15] [] t226943 = true := by
  decide +kernel
def t226942 : CertTree := (.conflictDup 4 6 7 10)
theorem t226942_ok : checkTreeNode 11 72 16 [1,7,3,13,12,9,5,15,4,2] [] [] t226942 = true := by
  decide +kernel
def t226941 : CertTree := (.dual 1 [] [])
theorem t226941_ok : checkTreeNode 11 72 16 [1,7,3,13,12,9,5,0,4,2] [15] [] t226941 = true := by
  decide +kernel
def t226940 : CertTree := (.conflictDup 3 6 6 10)
theorem t226940_ok : checkTreeNode 11 72 16 [1,7,3,13,12,5,9,15,4,2] [] [] t226940 = true := by
  decide +kernel
def t226939 : CertTree := (.dual 1 [] [])
theorem t226939_ok : checkTreeNode 11 72 16 [1,7,3,13,12,5,9,0,4,2] [15] [] t226939 = true := by
  decide +kernel
def t226938 : CertTree := (.conflictDup 0 5 6 10)
theorem t226938_ok : checkTreeNode 11 72 16 [1,7,3,13,9,5,12,15,4,2] [] [] t226938 = true := by
  decide +kernel
def t226937 : CertTree := (.dual 1 [] [])
theorem t226937_ok : checkTreeNode 11 72 16 [1,7,3,13,9,5,12,0,4,2] [15] [] t226937 = true := by
  decide +kernel
def t222793 : CertTree := (.branch false t226948 [(6,t226949)])
theorem t222793_ok : checkTreeNode 11 72 15 [1,13,3,7,12,8,0,5,4,2] [] [] t222793 = true := by
  dsimp only [t222793, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t226948_ok,t226949_ok]
  decide +kernel
def t222792 : CertTree := (.conflictDup 1 4 7 10)
theorem t222792_ok : checkTreeNode 11 72 15 [1,9,3,8,7,0,5,14,4,2] [] [] t222792 = true := by
  decide +kernel
def t222791 : CertTree := (.conflictDup 0 4 4 6)
theorem t222791_ok : checkTreeNode 11 72 15 [1,9,3,8,7,14,5,0,4,2] [] [] t222791 = true := by
  decide +kernel
def t222790 : CertTree := (.dual 30 [(1,p 0x54a41ca9062873103186),(2,p 0x2a520e4473143188),(2,p 0x29081e318a),(1,p 0x318c)] [])
theorem t222790_ok : checkTreeNode 11 72 15 [1,9,3,8,7,0,5,0,4,2] [14] [] t222790 = true := by
  decide +kernel
def t222789 : CertTree := (.advance 6 8 t226947)
theorem t222789_ok : checkTreeNode 11 72 15 [1,8,3,0,7,13,5,10,4,2] [] [] t222789 = true := by
  dsimp only [t222789, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t226947_ok]
  decide +kernel
def t222788 : CertTree := (.conflictDup 3 5 7 10)
theorem t222788_ok : checkTreeNode 11 72 15 [1,8,3,13,7,10,5,14,4,2] [] [] t222788 = true := by
  decide +kernel
def t222787 : CertTree := (.advance 5 7 t226946)
theorem t222787_ok : checkTreeNode 11 72 15 [1,8,3,13,7,10,5,0,4,2] [14] [] t222787 = true := by
  dsimp only [t222787, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t226946_ok]
  decide +kernel
def t222786 : CertTree := (.advance 5 7 t226945)
theorem t222786_ok : checkTreeNode 11 72 15 [1,8,3,0,7,10,5,14,4,2] [13] [] t222786 = true := by
  dsimp only [t222786, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t226945_ok]
  decide +kernel
def t222785 : CertTree := (.conflictDup 2 4 4 6)
theorem t222785_ok : checkTreeNode 11 72 15 [1,8,3,14,7,10,5,0,4,2] [13] [] t222785 = true := by
  decide +kernel
def t222784 : CertTree := (.dual 30 [(1,p 0x15290714830841478c41852082902),(2,p 0xa94838841868a41842082102),(2,p 0xa4202908),(1,p 0x2108)] [])
theorem t222784_ok : checkTreeNode 11 72 15 [1,8,3,0,7,10,5,0,4,2] [14,13] [] t222784 = true := by
  decide +kernel
def t222783 : CertTree := (.conflictDup 2 5 7 10)
theorem t222783_ok : checkTreeNode 11 72 15 [1,8,3,10,7,0,5,14,4,2] [] [] t222783 = true := by
  decide +kernel
def t222782 : CertTree := (.conflictDup 1 4 4 6)
theorem t222782_ok : checkTreeNode 11 72 15 [1,8,3,10,7,14,5,0,4,2] [] [] t222782 = true := by
  decide +kernel
def t222781 : CertTree := (.dual 10002 [(1667,p 0x1529071e398a),(3333,p 0x318c)] [])
theorem t222781_ok : checkTreeNode 11 72 15 [1,8,3,10,7,0,5,0,4,2] [14] [] t222781 = true := by
  decide +kernel
def t222780 : CertTree := (.branch false t226943 [(3,t226944)])
theorem t222780_ok : checkTreeNode 11 72 15 [1,7,3,0,12,9,5,13,4,2] [] [] t222780 = true := by
  dsimp only [t222780, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t226943_ok,t226944_ok]
  decide +kernel
def t222779 : CertTree := (.branch false t226941 [(7,t226942)])
theorem t222779_ok : checkTreeNode 11 72 15 [1,7,3,13,12,9,5,0,4,2] [] [] t222779 = true := by
  dsimp only [t222779, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t226941_ok,t226942_ok]
  decide +kernel
def t222778 : CertTree := (.conflictDup 2 5 6 10)
theorem t222778_ok : checkTreeNode 11 72 15 [1,7,3,13,9,12,5,14,4,2] [] [] t222778 = true := by
  decide +kernel
def t222777 : CertTree := (.dual 6 [(1,p 0x2a520e)] [])
theorem t222777_ok : checkTreeNode 11 72 15 [1,7,3,13,9,12,5,0,4,2] [14] [] t222777 = true := by
  decide +kernel
def t222776 : CertTree := (.branch false t226939 [(7,t226940)])
theorem t222776_ok : checkTreeNode 11 72 15 [1,7,3,13,12,5,9,0,4,2] [] [] t222776 = true := by
  dsimp only [t222776, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t226939_ok,t226940_ok]
  decide +kernel
def t222775 : CertTree := (.branch false t226937 [(7,t226938)])
theorem t222775_ok : checkTreeNode 11 72 15 [1,7,3,13,9,5,12,0,4,2] [] [] t222775 = true := by
  dsimp only [t222775, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t226937_ok,t226938_ok]
  decide +kernel
def t213088 : CertTree := (.conflictDup 2 5 6 10)
theorem t213088_ok : checkTreeNode 11 72 14 [1,0,3,7,13,8,12,5,4,2] [] [] t213088 = true := by
  decide +kernel
def t213087 : CertTree := (.conflictDup 1 4 6 10)
theorem t213087_ok : checkTreeNode 11 72 14 [1,13,3,7,0,8,12,5,4,2] [] [] t213087 = true := by
  decide +kernel
def t213086 : CertTree := (.dual 30 [(1,p 0x22394818a3162882),(2,p 0x1e314814a3122082),(2,p 0xd14a40e1882),(1,p 0x14a50a1082)] [])
theorem t213086_ok : checkTreeNode 11 72 14 [1,0,3,7,0,8,12,5,4,2] [13] [] t213086 = true := by
  decide +kernel
def t213085 : CertTree := (.conflictDup 2 5 6 9)
theorem t213085_ok : checkTreeNode 11 72 14 [1,0,3,7,12,8,13,5,4,2] [] [] t213085 = true := by
  decide +kernel
def t213084 : CertTree := (.advance 0 2 t222793)
theorem t213084_ok : checkTreeNode 11 72 14 [1,13,3,7,12,8,0,5,4,2] [] [] t213084 = true := by
  dsimp only [t213084, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t222793_ok]
  decide +kernel
def t213083 : CertTree := (.dual 9998 [(833,p 0x2a51cc1ce5122082),(2500,p 0x1ce70a1082)] [])
theorem t213083_ok : checkTreeNode 11 72 14 [1,0,3,7,12,8,0,5,4,2] [13] [] t213083 = true := by
  decide +kernel
def t213082 : CertTree := (.conflictDup 4 6 6 9)
theorem t213082_ok : checkTreeNode 11 72 14 [1,0,3,7,8,13,12,5,4,2] [] [] t213082 = true := by
  decide +kernel
def t213081 : CertTree := (.conflictDup 1 4 6 10)
theorem t213081_ok : checkTreeNode 11 72 14 [1,13,3,7,8,0,12,5,4,2] [] [] t213081 = true := by
  decide +kernel
def t213080 : CertTree := (.dual 30 [(1,p 0x548314398818c3162882),(2,p 0x22398a18c4122082),(2,p 0xf18c50e1882),(1,p 0x18c60a1082)] [])
theorem t213080_ok : checkTreeNode 11 72 14 [1,0,3,7,8,0,12,5,4,2] [13] [] t213080 = true := by
  decide +kernel
def t213079 : CertTree := (.conflictDup 2 5 6 8)
theorem t213079_ok : checkTreeNode 11 72 14 [1,0,3,7,8,12,13,5,4,2] [] [] t213079 = true := by
  decide +kernel
def t213078 : CertTree := (.dual 2 [(2,p 0x39ce)] [])
theorem t213078_ok : checkTreeNode 11 72 14 [1,13,3,7,8,12,0,5,4,2] [] [] t213078 = true := by
  decide +kernel
def t213077 : CertTree := (.dual 30 [(1,p 0x54a39841ca1ce4162882),(2,p 0x2a41cc1ce5122082),(2,p 0xf1ce60e1882),(1,p 0x1ce70a1082)] [])
theorem t213077_ok : checkTreeNode 11 72 14 [1,0,3,7,8,12,0,5,4,2] [13] [] t213077 = true := by
  decide +kernel
def t213076 : CertTree := (.branch false t222790 [(5,t222791),(7,t222792)])
theorem t213076_ok : checkTreeNode 11 72 14 [1,9,3,8,7,0,5,0,4,2] [] [] t213076 = true := by
  dsimp only [t213076, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t222790_ok,t222791_ok,t222792_ok]
  decide +kernel
def t213075 : CertTree := (.advance 7 9 t222789)
theorem t213075_ok : checkTreeNode 11 72 14 [1,8,3,0,7,13,5,10,4,2] [] [] t213075 = true := by
  dsimp only [t213075, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t222789_ok]
  decide +kernel
def t213074 : CertTree := (.conflictDup 2 4 7 10)
theorem t213074_ok : checkTreeNode 11 72 14 [1,8,3,13,7,0,5,10,4,2] [] [] t213074 = true := by
  decide +kernel
def t213073 : CertTree := (.dual 5 [(1,p 0x1e398a2c520c2104)] [])
theorem t213073_ok : checkTreeNode 11 72 14 [1,8,3,0,7,0,5,10,4,2] [13] [] t213073 = true := by
  decide +kernel
def t213072 : CertTree := (.conflictDup 4 6 7 9)
theorem t213072_ok : checkTreeNode 11 72 14 [1,8,3,0,7,10,5,13,4,2] [] [] t213072 = true := by
  decide +kernel
def t213071 : CertTree := (.branch false t222787 [(7,t222788)])
theorem t213071_ok : checkTreeNode 11 72 14 [1,8,3,13,7,10,5,0,4,2] [] [] t213071 = true := by
  dsimp only [t213071, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t222787_ok,t222788_ok]
  decide +kernel
def t213070 : CertTree := (.branch false t222784 [(3,t222785),(7,t222786)])
theorem t213070_ok : checkTreeNode 11 72 14 [1,8,3,0,7,10,5,0,4,2] [13] [] t213070 = true := by
  dsimp only [t213070, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t222784_ok,t222785_ok,t222786_ok]
  decide +kernel
def t213069 : CertTree := (.branch false t222781 [(5,t222782),(7,t222783)])
theorem t213069_ok : checkTreeNode 11 72 14 [1,8,3,10,7,0,5,0,4,2] [] [] t213069 = true := by
  dsimp only [t213069, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t222781_ok,t222782_ok,t222783_ok]
  decide +kernel
def t213068 : CertTree := (.advance 5 7 t222780)
theorem t213068_ok : checkTreeNode 11 72 14 [1,7,3,0,12,9,5,13,4,2] [] [] t213068 = true := by
  dsimp only [t213068, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t222780_ok]
  decide +kernel
def t213067 : CertTree := (.advance 5 7 t222779)
theorem t213067_ok : checkTreeNode 11 72 14 [1,7,3,13,12,9,5,0,4,2] [] [] t213067 = true := by
  dsimp only [t213067, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t222779_ok]
  decide +kernel
def t213066 : CertTree := (.dual 1 [(1,p 0x2108)] [])
theorem t213066_ok : checkTreeNode 11 72 14 [1,7,3,0,12,9,5,0,4,2] [13] [] t213066 = true := by
  decide +kernel
def t213065 : CertTree := (.conflictDup 5 7 7 10)
theorem t213065_ok : checkTreeNode 11 72 14 [1,7,3,0,9,13,5,12,4,2] [] [] t213065 = true := by
  decide +kernel
def t213064 : CertTree := (.conflictDup 2 4 7 9)
theorem t213064_ok : checkTreeNode 11 72 14 [1,7,3,13,9,0,5,12,4,2] [] [] t213064 = true := by
  decide +kernel
def t213063 : CertTree := (.dual 5 [(1,p 0x1e398a2c520c2104)] [])
theorem t213063_ok : checkTreeNode 11 72 14 [1,7,3,0,9,0,5,12,4,2] [13] [] t213063 = true := by
  decide +kernel
def t213062 : CertTree := (.conflictDup 5 7 7 9)
theorem t213062_ok : checkTreeNode 11 72 14 [1,7,3,0,9,12,5,13,4,2] [] [] t213062 = true := by
  decide +kernel
def t213061 : CertTree := (.branch false t222777 [(7,t222778)])
theorem t213061_ok : checkTreeNode 11 72 14 [1,7,3,13,9,12,5,0,4,2] [] [] t213061 = true := by
  dsimp only [t213061, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t222777_ok,t222778_ok]
  decide +kernel
def t213060 : CertTree := (.dual 6 [(1,p 0x54a41c58a41842082102)] [])
theorem t213060_ok : checkTreeNode 11 72 14 [1,7,3,0,9,12,5,0,4,2] [13] [] t213060 = true := by
  decide +kernel
def t213059 : CertTree := (.conflictDup 2 5 6 10)
theorem t213059_ok : checkTreeNode 11 72 14 [1,7,3,12,9,0,5,13,4,2] [] [] t213059 = true := by
  decide +kernel
def t213058 : CertTree := (.conflictDup 1 4 4 6)
theorem t213058_ok : checkTreeNode 11 72 14 [1,7,3,12,9,13,5,0,4,2] [] [] t213058 = true := by
  decide +kernel
def t213057 : CertTree := (.dual 10002 [(1667,p 0x1529071e398a),(3333,p 0x318c)] [])
theorem t213057_ok : checkTreeNode 11 72 14 [1,7,3,12,9,0,5,0,4,2] [13] [] t213057 = true := by
  decide +kernel
def t213056 : CertTree := (.conflictDup 4 6 7 10)
theorem t213056_ok : checkTreeNode 11 72 14 [1,7,3,0,13,5,9,12,4,2] [] [] t213056 = true := by
  decide +kernel
def t213055 : CertTree := (.conflictDup 2 4 7 9)
theorem t213055_ok : checkTreeNode 11 72 14 [1,7,3,13,0,5,9,12,4,2] [] [] t213055 = true := by
  decide +kernel
def t213054 : CertTree := (.dual 2 [(1,p 0x122106)] [])
theorem t213054_ok : checkTreeNode 11 72 14 [1,7,3,0,0,5,9,12,4,2] [13] [] t213054 = true := by
  decide +kernel
def t213053 : CertTree := (.conflictDup 4 6 7 9)
theorem t213053_ok : checkTreeNode 11 72 14 [1,7,3,0,12,5,9,13,4,2] [] [] t213053 = true := by
  decide +kernel
def t213052 : CertTree := (.advance 5 7 t222776)
theorem t213052_ok : checkTreeNode 11 72 14 [1,7,3,13,12,5,9,0,4,2] [] [] t213052 = true := by
  dsimp only [t213052, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t222776_ok]
  decide +kernel
def t213051 : CertTree := (.dual 1 [(1,p 0x2108)] [])
theorem t213051_ok : checkTreeNode 11 72 14 [1,7,3,0,12,5,9,0,4,2] [13] [] t213051 = true := by
  decide +kernel
def t213050 : CertTree := (.conflictDup 5 7 7 10)
theorem t213050_ok : checkTreeNode 11 72 14 [1,7,3,0,9,5,13,12,4,2] [] [] t213050 = true := by
  decide +kernel
def t213049 : CertTree := (.conflictDup 2 4 7 9)
theorem t213049_ok : checkTreeNode 11 72 14 [1,7,3,13,9,5,0,12,4,2] [] [] t213049 = true := by
  decide +kernel
def t213048 : CertTree := (.dual 2 [(2,p 0x39ce)] [])
theorem t213048_ok : checkTreeNode 11 72 14 [1,7,3,0,9,5,0,12,4,2] [13] [] t213048 = true := by
  decide +kernel
def t213047 : CertTree := (.conflictDup 5 7 7 9)
theorem t213047_ok : checkTreeNode 11 72 14 [1,7,3,0,9,5,12,13,4,2] [] [] t213047 = true := by
  decide +kernel
def t213046 : CertTree := (.advance 4 6 t222775)
theorem t213046_ok : checkTreeNode 11 72 14 [1,7,3,13,9,5,12,0,4,2] [] [] t213046 = true := by
  dsimp only [t213046, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t222775_ok]
  decide +kernel
def t213045 : CertTree := (.dual 1 [(1,p 0x2108)] [])
theorem t213045_ok : checkTreeNode 11 72 14 [1,7,3,0,9,5,12,0,4,2] [13] [] t213045 = true := by
  decide +kernel
def t193941 : CertTree := (.conflictDup 2 5 6 9)
theorem t193941_ok : checkTreeNode 11 72 13 [1,0,3,10,8,7,12,5,4,2] [] [] t193941 = true := by
  decide +kernel
def t193940 : CertTree := (.conflictDup 1 3 4 6)
theorem t193940_ok : checkTreeNode 11 72 13 [1,12,3,10,8,7,0,5,4,2] [] [] t193940 = true := by
  decide +kernel
def t193939 : CertTree := (.dual 9998 [(833,p 0x2a51cc1ce5122082),(2500,p 0x1ce70a1082)] [])
theorem t193939_ok : checkTreeNode 11 72 13 [1,0,3,10,8,7,0,5,4,2] [12] [] t193939 = true := by
  decide +kernel
def t193938 : CertTree := (.conflictDup 3 5 6 8)
theorem t193938_ok : checkTreeNode 11 72 13 [1,0,3,10,7,8,12,5,4,2] [] [] t193938 = true := by
  decide +kernel
def t193937 : CertTree := (.conflictDup 1 3 4 6)
theorem t193937_ok : checkTreeNode 11 72 13 [1,12,3,10,7,8,0,5,4,2] [] [] t193937 = true := by
  decide +kernel
def t193936 : CertTree := (.dual 30 [(1,p 0x54a39841ca1ce4162882),(2,p 0x2a41cc1ce5122082),(2,p 0xf1ce60e1882),(1,p 0x1ce70a1082)] [])
theorem t193936_ok : checkTreeNode 11 72 13 [1,0,3,10,7,8,0,5,4,2] [12] [] t193936 = true := by
  decide +kernel
def t193935 : CertTree := (.branch false t213086 [(1,t213087),(4,t213088)])
theorem t193935_ok : checkTreeNode 11 72 13 [1,0,3,7,0,8,12,5,4,2] [] [] t193935 = true := by
  dsimp only [t193935, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t213086_ok,t213087_ok,t213088_ok]
  decide +kernel
def t193934 : CertTree := (.branch false t213083 [(1,t213084),(6,t213085)])
theorem t193934_ok : checkTreeNode 11 72 13 [1,0,3,7,12,8,0,5,4,2] [] [] t193934 = true := by
  dsimp only [t193934, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t213083_ok,t213084_ok,t213085_ok]
  decide +kernel
def t193933 : CertTree := (.dual 1 [(1,p 0x739c294a)] [])
theorem t193933_ok : checkTreeNode 11 72 13 [1,12,3,7,0,8,0,5,4,2] [] [] t193933 = true := by
  decide +kernel
def t193932 : CertTree := (.dual 10002 [(833,p 0x1524e61a314818a3122082),(834,p 0x1320e61a314814a3122082)] [])
theorem t193932_ok : checkTreeNode 11 72 13 [1,0,3,7,0,8,0,5,4,2] [12] [] t193932 = true := by
  decide +kernel
def t193931 : CertTree := (.branch false t213080 [(1,t213081),(5,t213082)])
theorem t193931_ok : checkTreeNode 11 72 13 [1,0,3,7,8,0,12,5,4,2] [] [] t193931 = true := by
  dsimp only [t193931, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t213080_ok,t213081_ok,t213082_ok]
  decide +kernel
def t193930 : CertTree := (.branch false t213077 [(1,t213078),(6,t213079)])
theorem t193930_ok : checkTreeNode 11 72 13 [1,0,3,7,8,12,0,5,4,2] [] [] t193930 = true := by
  dsimp only [t193930, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t213077_ok,t213078_ok,t213079_ok]
  decide +kernel
def t193929 : CertTree := (.conflictDup 1 3 3 5)
theorem t193929_ok : checkTreeNode 11 72 13 [1,12,3,7,8,0,0,5,4,2] [] [] t193929 = true := by
  decide +kernel
def t193928 : CertTree := (.dual 30 [(1,p 0x15548314398818c3162882),(2,p 0xaa2398a18c4122082),(2,p 0x3cf18c50e1882),(1,p 0xf18c60a1082)] [])
theorem t193928_ok : checkTreeNode 11 72 13 [1,0,3,7,8,0,0,5,4,2] [12] [] t193928 = true := by
  decide +kernel
def t193927 : CertTree := (.advance 0 3 t213076)
theorem t193927_ok : checkTreeNode 11 72 13 [1,9,3,8,7,0,5,0,4,2] [] [] t193927 = true := by
  dsimp only [t193927, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t213076_ok]
  decide +kernel
def t193926 : CertTree := (.branch false t213073 [(3,t213074),(5,t213075)])
theorem t193926_ok : checkTreeNode 11 72 13 [1,8,3,0,7,0,5,10,4,2] [] [] t193926 = true := by
  dsimp only [t193926, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t213073_ok,t213074_ok,t213075_ok]
  decide +kernel
def t193925 : CertTree := (.branch false t213070 [(3,t213071),(7,t213072)])
theorem t193925_ok : checkTreeNode 11 72 13 [1,8,3,0,7,10,5,0,4,2] [] [] t193925 = true := by
  dsimp only [t193925, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t213070_ok,t213071_ok,t213072_ok]
  decide +kernel
def t193924 : CertTree := (.advance 2 4 t213069)
theorem t193924_ok : checkTreeNode 11 72 13 [1,8,3,10,7,0,5,0,4,2] [] [] t193924 = true := by
  dsimp only [t193924, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t213069_ok]
  decide +kernel
def t193923 : CertTree := (.dual 2 [(1,p 0x5922106)] [])
theorem t193923_ok : checkTreeNode 11 72 13 [1,7,3,0,0,9,5,12,4,2] [] [] t193923 = true := by
  decide +kernel
def t193922 : CertTree := (.branch false t213066 [(3,t213067),(7,t213068)])
theorem t193922_ok : checkTreeNode 11 72 13 [1,7,3,0,12,9,5,0,4,2] [] [] t193922 = true := by
  dsimp only [t193922, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t213066_ok,t213067_ok,t213068_ok]
  decide +kernel
def t193921 : CertTree := (.dual 1 [(1,p 0x8420294a)] [])
theorem t193921_ok : checkTreeNode 11 72 13 [1,7,3,12,0,9,5,0,4,2] [] [] t193921 = true := by
  decide +kernel
def t193920 : CertTree := (.dual 1 [(1,p 0x162108)] [])
theorem t193920_ok : checkTreeNode 11 72 13 [1,7,3,0,0,9,5,0,4,2] [12] [] t193920 = true := by
  decide +kernel
def t193919 : CertTree := (.branch false t213063 [(3,t213064),(5,t213065)])
theorem t193919_ok : checkTreeNode 11 72 13 [1,7,3,0,9,0,5,12,4,2] [] [] t193919 = true := by
  dsimp only [t193919, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t213063_ok,t213064_ok,t213065_ok]
  decide +kernel
def t193918 : CertTree := (.branch false t213060 [(3,t213061),(7,t213062)])
theorem t193918_ok : checkTreeNode 11 72 13 [1,7,3,0,9,12,5,0,4,2] [] [] t193918 = true := by
  dsimp only [t193918, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t213060_ok,t213061_ok,t213062_ok]
  decide +kernel
def t193917 : CertTree := (.branch false t213057 [(5,t213058),(7,t213059)])
theorem t193917_ok : checkTreeNode 11 72 13 [1,7,3,12,9,0,5,0,4,2] [] [] t193917 = true := by
  dsimp only [t193917, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t213057_ok,t213058_ok,t213059_ok]
  decide +kernel
def t193916 : CertTree := (.dual 2 [(1,p 0x4a1018c6122106)] [])
theorem t193916_ok : checkTreeNode 11 72 13 [1,7,3,0,9,0,5,0,4,2] [12] [] t193916 = true := by
  decide +kernel
def t193915 : CertTree := (.branch false t213054 [(3,t213055),(4,t213056)])
theorem t193915_ok : checkTreeNode 11 72 13 [1,7,3,0,0,5,9,12,4,2] [] [] t193915 = true := by
  dsimp only [t193915, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t213054_ok,t213055_ok,t213056_ok]
  decide +kernel
def t193914 : CertTree := (.branch false t213051 [(3,t213052),(7,t213053)])
theorem t193914_ok : checkTreeNode 11 72 13 [1,7,3,0,12,5,9,0,4,2] [] [] t193914 = true := by
  dsimp only [t193914, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t213051_ok,t213052_ok,t213053_ok]
  decide +kernel
def t193913 : CertTree := (.dual 1 [(1,p 0x8420294a)] [])
theorem t193913_ok : checkTreeNode 11 72 13 [1,7,3,12,0,5,9,0,4,2] [] [] t193913 = true := by
  decide +kernel
def t193912 : CertTree := (.dual 1 [(1,p 0x162108)] [])
theorem t193912_ok : checkTreeNode 11 72 13 [1,7,3,0,0,5,9,0,4,2] [12] [] t193912 = true := by
  decide +kernel
def t193911 : CertTree := (.branch false t213048 [(3,t213049),(6,t213050)])
theorem t193911_ok : checkTreeNode 11 72 13 [1,7,3,0,9,5,0,12,4,2] [] [] t193911 = true := by
  dsimp only [t193911, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t213048_ok,t213049_ok,t213050_ok]
  decide +kernel
def t193910 : CertTree := (.branch false t213045 [(3,t213046),(7,t213047)])
theorem t193910_ok : checkTreeNode 11 72 13 [1,7,3,0,9,5,12,0,4,2] [] [] t193910 = true := by
  dsimp only [t193910, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t213045_ok,t213046_ok,t213047_ok]
  decide +kernel
def t193909 : CertTree := (.dual 1 [(1,p 0x2239ce)] [])
theorem t193909_ok : checkTreeNode 11 72 13 [1,7,3,12,9,5,0,0,4,2] [] [] t193909 = true := by
  decide +kernel
def t193908 : CertTree := (.dual 1 [(1,p 0x739c2108)] [])
theorem t193908_ok : checkTreeNode 11 72 13 [1,7,3,0,9,5,0,0,4,2] [12] [] t193908 = true := by
  decide +kernel
def t164931 : CertTree := (.branch false t193939 [(1,t193940),(6,t193941)])
theorem t164931_ok : checkTreeNode 11 72 12 [1,0,3,10,8,7,0,5,4,2] [] [] t164931 = true := by
  dsimp only [t164931, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t193939_ok,t193940_ok,t193941_ok]
  decide +kernel
def t164930 : CertTree := (.branch false t193936 [(1,t193937),(6,t193938)])
theorem t164930_ok : checkTreeNode 11 72 12 [1,0,3,10,7,8,0,5,4,2] [] [] t164930 = true := by
  dsimp only [t164930, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t193936_ok,t193937_ok,t193938_ok]
  decide +kernel
def t164929 : CertTree := (.branch false t193932 [(1,t193933),(4,t193934),(6,t193935)])
theorem t164929_ok : checkTreeNode 11 72 12 [1,0,3,7,0,8,0,5,4,2] [] [] t164929 = true := by
  dsimp only [t164929, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t193932_ok,t193933_ok,t193934_ok,t193935_ok]
  decide +kernel
def t164928 : CertTree := (.branch false t193928 [(1,t193929),(5,t193930),(6,t193931)])
theorem t164928_ok : checkTreeNode 11 72 12 [1,0,3,7,8,0,0,5,4,2] [] [] t164928 = true := by
  dsimp only [t164928, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t193928_ok,t193929_ok,t193930_ok,t193931_ok]
  decide +kernel
def t164927 : CertTree := (.advance 1 3 t193927)
theorem t164927_ok : checkTreeNode 11 72 12 [1,9,3,8,7,0,5,0,4,2] [] [] t164927 = true := by
  dsimp only [t164927, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t193927_ok]
  decide +kernel
def t164926 : CertTree := (.advance 0 3 t193926)
theorem t164926_ok : checkTreeNode 11 72 12 [1,8,3,0,7,0,5,10,4,2] [] [] t164926 = true := by
  dsimp only [t164926, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t193926_ok]
  decide +kernel
def t164925 : CertTree := (.advance 0 3 t193925)
theorem t164925_ok : checkTreeNode 11 72 12 [1,8,3,0,7,10,5,0,4,2] [] [] t164925 = true := by
  dsimp only [t164925, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t193925_ok]
  decide +kernel
def t164924 : CertTree := (.advance 0 3 t193924)
theorem t164924_ok : checkTreeNode 11 72 12 [1,8,3,10,7,0,5,0,4,2] [] [] t164924 = true := by
  dsimp only [t164924, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t193924_ok]
  decide +kernel
def t164923 : CertTree := (.conflictDup 4 6 7 10)
theorem t164923_ok : checkTreeNode 11 72 12 [1,0,3,7,9,8,5,11,4,2] [] [] t164923 = true := by
  decide +kernel
def t164922 : CertTree := (.conflictDup 0 4 4 7)
theorem t164922_ok : checkTreeNode 11 72 12 [1,11,3,7,9,8,5,0,4,2] [] [] t164922 = true := by
  decide +kernel
def t164921 : CertTree := (.dual 30 [(1,p 0x54a41c520c2105162882),(2,p 0x2a520e2106122082),(2,p 0x29080e1882),(1,p 0xa1082)] [])
theorem t164921_ok : checkTreeNode 11 72 12 [1,0,3,7,9,8,5,0,4,2] [11] [] t164921 = true := by
  decide +kernel
def t164920 : CertTree := (.conflictDup 4 6 7 10)
theorem t164920_ok : checkTreeNode 11 72 12 [1,0,3,7,8,9,5,11,4,2] [] [] t164920 = true := by
  decide +kernel
def t164919 : CertTree := (.conflictDup 1 3 5 7)
theorem t164919_ok : checkTreeNode 11 72 12 [1,11,3,7,8,9,5,0,4,2] [] [] t164919 = true := by
  decide +kernel
def t164918 : CertTree := (.dual 30 [(1,p 0x54a41c520c2105162882),(2,p 0x2a520e2106122082),(2,p 0x29080e1882),(1,p 0xa1082)] [])
theorem t164918_ok : checkTreeNode 11 72 12 [1,0,3,7,8,9,5,0,4,2] [11] [] t164918 = true := by
  decide +kernel
def t164917 : CertTree := (.branch false t193920 [(3,t193921),(4,t193922),(7,t193923)])
theorem t164917_ok : checkTreeNode 11 72 12 [1,7,3,0,0,9,5,0,4,2] [] [] t164917 = true := by
  dsimp only [t164917, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t193920_ok,t193921_ok,t193922_ok,t193923_ok]
  decide +kernel
def t164916 : CertTree := (.branch false t193916 [(3,t193917),(5,t193918),(7,t193919)])
theorem t164916_ok : checkTreeNode 11 72 12 [1,7,3,0,9,0,5,0,4,2] [] [] t164916 = true := by
  dsimp only [t164916, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t193916_ok,t193917_ok,t193918_ok,t193919_ok]
  decide +kernel
def t164915 : CertTree := (.conflictDup 2 5 6 8)
theorem t164915_ok : checkTreeNode 11 72 12 [1,0,3,7,9,5,8,11,4,2] [] [] t164915 = true := by
  decide +kernel
def t164914 : CertTree := (.conflictDup 0 4 4 7)
theorem t164914_ok : checkTreeNode 11 72 12 [1,11,3,7,9,5,8,0,4,2] [] [] t164914 = true := by
  decide +kernel
def t164913 : CertTree := (.dual 30 [(1,p 0x54a41c520c2105162882),(2,p 0x2a520e2106122082),(2,p 0x29080e1882),(1,p 0xa1082)] [])
theorem t164913_ok : checkTreeNode 11 72 12 [1,0,3,7,9,5,8,0,4,2] [11] [] t164913 = true := by
  decide +kernel
def t164912 : CertTree := (.conflictDup 3 5 7 9)
theorem t164912_ok : checkTreeNode 11 72 12 [1,0,3,7,8,5,9,11,4,2] [] [] t164912 = true := by
  decide +kernel
def t164911 : CertTree := (.conflictDup 1 3 5 7)
theorem t164911_ok : checkTreeNode 11 72 12 [1,11,3,7,8,5,9,0,4,2] [] [] t164911 = true := by
  decide +kernel
def t164910 : CertTree := (.dual 30 [(1,p 0x54a41c520c2105162882),(2,p 0x2a520e2106122082),(2,p 0x29080e1882),(1,p 0xa1082)] [])
theorem t164910_ok : checkTreeNode 11 72 12 [1,0,3,7,8,5,9,0,4,2] [11] [] t164910 = true := by
  decide +kernel
def t164909 : CertTree := (.branch false t193912 [(3,t193913),(4,t193914),(7,t193915)])
theorem t164909_ok : checkTreeNode 11 72 12 [1,7,3,0,0,5,9,0,4,2] [] [] t164909 = true := by
  dsimp only [t164909, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t193912_ok,t193913_ok,t193914_ok,t193915_ok]
  decide +kernel
def t164908 : CertTree := (.branch false t193908 [(3,t193909),(6,t193910),(7,t193911)])
theorem t164908_ok : checkTreeNode 11 72 12 [1,7,3,0,9,5,0,0,4,2] [] [] t164908 = true := by
  dsimp only [t164908, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t193908_ok,t193909_ok,t193910_ok,t193911_ok]
  decide +kernel
def t128366 : CertTree := (.conflictDup 4 6 6 8)
theorem t128366_ok : checkTreeNode 11 72 11 [1,0,3,0,8,7,10,5,4,2] [] [] t128366 = true := by
  decide +kernel
def t128365 : CertTree := (.advance 7 10 t164931)
theorem t128365_ok : checkTreeNode 11 72 11 [1,0,3,10,8,7,0,5,4,2] [] [] t128365 = true := by
  dsimp only [t128365, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t164931_ok]
  decide +kernel
def t128364 : CertTree := (.conflictDup 0 2 7 10)
theorem t128364_ok : checkTreeNode 11 72 11 [1,10,3,0,8,7,0,5,4,2] [] [] t128364 = true := by
  decide +kernel
def t128363 : CertTree := (.dual 10002 [(417,p 0xa92730d1883122082),(625,p 0xa90730b14830e1882),(833,p 0x12738b14830e1882),(417,p 0x10738910830e1882)] [])
theorem t128363_ok : checkTreeNode 11 72 11 [1,0,3,0,8,7,0,5,4,2] [10] [] t128363 = true := by
  decide +kernel
def t128362 : CertTree := (.conflictDup 4 6 6 9)
theorem t128362_ok : checkTreeNode 11 72 11 [1,0,3,0,7,10,8,5,4,2] [] [] t128362 = true := by
  decide +kernel
def t128361 : CertTree := (.conflictDup 3 5 6 9)
theorem t128361_ok : checkTreeNode 11 72 11 [1,0,3,10,7,0,8,5,4,2] [] [] t128361 = true := by
  decide +kernel
def t128360 : CertTree := (.conflictDup 0 2 7 10)
theorem t128360_ok : checkTreeNode 11 72 11 [1,10,3,0,7,0,8,5,4,2] [] [] t128360 = true := by
  decide +kernel
def t128359 : CertTree := (.dual 30 [(1,p 0xa90628f1883162882),(2,p 0x88e628d1483122082),(2,p 0x1e318a14840e1882),(1,p 0x318c10840a1082)] [])
theorem t128359_ok : checkTreeNode 11 72 11 [1,0,3,0,7,0,8,5,4,2] [10] [] t128359 = true := by
  decide +kernel
def t128358 : CertTree := (.conflictDup 4 6 6 8)
theorem t128358_ok : checkTreeNode 11 72 11 [1,0,3,0,7,8,10,5,4,2] [] [] t128358 = true := by
  decide +kernel
def t128357 : CertTree := (.advance 7 10 t164930)
theorem t128357_ok : checkTreeNode 11 72 11 [1,0,3,10,7,8,0,5,4,2] [] [] t128357 = true := by
  dsimp only [t128357, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t164930_ok]
  decide +kernel
def t128356 : CertTree := (.conflictDup 0 2 7 10)
theorem t128356_ok : checkTreeNode 11 72 11 [1,10,3,0,7,8,0,5,4,2] [] [] t128356 = true := by
  decide +kernel
def t128355 : CertTree := (.dual 10002 [(417,p 0xa92730d1883122082),(625,p 0xa90730b14830e1882),(833,p 0x12738b14830e1882),(417,p 0x10738910830e1882)] [])
theorem t128355_ok : checkTreeNode 11 72 11 [1,0,3,0,7,8,0,5,4,2] [10] [] t128355 = true := by
  decide +kernel
def t128354 : CertTree := (.advance 7 10 t164929)
theorem t128354_ok : checkTreeNode 11 72 11 [1,0,3,7,0,8,0,5,4,2] [] [] t128354 = true := by
  dsimp only [t128354, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t164929_ok]
  decide +kernel
def t128353 : CertTree := (.advance 7 10 t164928)
theorem t128353_ok : checkTreeNode 11 72 11 [1,0,3,7,8,0,0,5,4,2] [] [] t128353 = true := by
  dsimp only [t128353, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t164928_ok]
  decide +kernel
def t128352 : CertTree := (.conflictDup 4 6 6 8)
theorem t128352_ok : checkTreeNode 11 72 11 [1,0,3,0,8,7,5,10,4,2] [9] [] t128352 = true := by
  decide +kernel
def t128351 : CertTree := (.dual 30 [(1,p 0x54a41c520c2105162882),(2,p 0x2a520e2106122082),(2,p 0x29080e1882),(1,p 0xa1082)] [])
theorem t128351_ok : checkTreeNode 11 72 11 [1,0,3,10,8,7,5,0,4,2] [9] [] t128351 = true := by
  decide +kernel
def t128350 : CertTree := (.dual 2 [(1,p 0x2108122106),(1,p 0x4210)] [])
theorem t128350_ok : checkTreeNode 11 72 11 [1,10,3,0,8,7,5,0,4,2] [9] [] t128350 = true := by
  decide +kernel
def t128349 : CertTree := (.dual 30 [(1,p 0x2a520e290610828f1883162882),(2,p 0x15290710830d1483122082),(2,p 0x521014840e1882),(1,p 0x10840a1082)] [])
theorem t128349_ok : checkTreeNode 11 72 11 [1,0,3,0,8,7,5,0,4,2] [10,9] [] t128349 = true := by
  decide +kernel
def t128348 : CertTree := (.conflictDup 3 5 6 9)
theorem t128348_ok : checkTreeNode 11 72 11 [1,0,3,8,10,7,5,9,4,2] [] [] t128348 = true := by
  decide +kernel
def t128347 : CertTree := (.conflictDup 1 3 7 9)
theorem t128347_ok : checkTreeNode 11 72 11 [1,10,3,8,0,7,5,9,4,2] [] [] t128347 = true := by
  decide +kernel
def t128346 : CertTree := (.dual 30 [(1,p 0x22394818a3162882),(2,p 0x1e314814a3122082),(2,p 0xd14a40e1882),(1,p 0x14a50a1082)] [])
theorem t128346_ok : checkTreeNode 11 72 11 [1,0,3,8,0,7,5,9,4,2] [10] [] t128346 = true := by
  decide +kernel
def t128345 : CertTree := (.conflictDup 4 6 7 10)
theorem t128345_ok : checkTreeNode 11 72 11 [1,0,3,8,9,7,5,10,4,2] [] [] t128345 = true := by
  decide +kernel
def t128344 : CertTree := (.conflictDup 1 4 4 7)
theorem t128344_ok : checkTreeNode 11 72 11 [1,10,3,8,9,7,5,0,4,2] [] [] t128344 = true := by
  decide +kernel
def t128343 : CertTree := (.dual 30 [(1,p 0x54a41c520c2105162882),(2,p 0x2a520e2106122082),(2,p 0x29080e1882),(1,p 0xa1082)] [])
theorem t128343_ok : checkTreeNode 11 72 11 [1,0,3,8,9,7,5,0,4,2] [10] [] t128343 = true := by
  decide +kernel
def t128342 : CertTree := (.conflictDup 3 5 7 10)
theorem t128342_ok : checkTreeNode 11 72 11 [1,0,3,9,7,8,5,10,4,2] [] [] t128342 = true := by
  decide +kernel
def t128341 : CertTree := (.conflictDup 1 3 5 7)
theorem t128341_ok : checkTreeNode 11 72 11 [1,10,3,9,7,8,5,0,4,2] [] [] t128341 = true := by
  decide +kernel
def t128340 : CertTree := (.dual 30 [(1,p 0x54a41c520c2105162882),(2,p 0x2a520e2106122082),(2,p 0x29080e1882),(1,p 0xa1082)] [])
theorem t128340_ok : checkTreeNode 11 72 11 [1,0,3,9,7,8,5,0,4,2] [10] [] t128340 = true := by
  decide +kernel
def t128339 : CertTree := (.conflictDup 4 6 6 8)
theorem t128339_ok : checkTreeNode 11 72 11 [1,0,3,0,7,8,5,10,4,2] [9] [] t128339 = true := by
  decide +kernel
def t128338 : CertTree := (.conflictDup 2 4 5 7)
theorem t128338_ok : checkTreeNode 11 72 11 [1,0,3,10,7,8,5,0,4,2] [9] [] t128338 = true := by
  decide +kernel
def t128337 : CertTree := (.conflictDup 1 3 5 7)
theorem t128337_ok : checkTreeNode 11 72 11 [1,10,3,0,7,8,5,0,4,2] [9] [] t128337 = true := by
  decide +kernel
def t128336 : CertTree := (.dual 30 [(1,p 0x2a520e290610828f1883162882),(2,p 0x15290710830d1483122082),(2,p 0x521014840e1882),(1,p 0x10840a1082)] [])
theorem t128336_ok : checkTreeNode 11 72 11 [1,0,3,0,7,8,5,0,4,2] [10,9] [] t128336 = true := by
  decide +kernel
def t128335 : CertTree := (.conflictDup 4 6 7 10)
theorem t128335_ok : checkTreeNode 11 72 11 [1,0,3,8,7,9,5,10,4,2] [] [] t128335 = true := by
  decide +kernel
def t128334 : CertTree := (.conflictDup 0 3 5 7)
theorem t128334_ok : checkTreeNode 11 72 11 [1,10,3,8,7,9,5,0,4,2] [] [] t128334 = true := by
  decide +kernel
def t128333 : CertTree := (.dual 30 [(1,p 0x54a41c520c2105162882),(2,p 0x2a520e2106122082),(2,p 0x29080e1882),(1,p 0xa1082)] [])
theorem t128333_ok : checkTreeNode 11 72 11 [1,0,3,8,7,9,5,0,4,2] [10] [] t128333 = true := by
  decide +kernel
def t128332 : CertTree := (.advance 2 4 t164927)
theorem t128332_ok : checkTreeNode 11 72 11 [1,9,3,8,7,0,5,0,4,2] [] [] t128332 = true := by
  dsimp only [t128332, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t164927_ok]
  decide +kernel
def t128331 : CertTree := (.advance 1 3 t164926)
theorem t128331_ok : checkTreeNode 11 72 11 [1,8,3,0,7,0,5,10,4,2] [] [] t128331 = true := by
  dsimp only [t128331, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t164926_ok]
  decide +kernel
def t128330 : CertTree := (.advance 1 3 t164925)
theorem t128330_ok : checkTreeNode 11 72 11 [1,8,3,0,7,10,5,0,4,2] [] [] t128330 = true := by
  dsimp only [t128330, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t164925_ok]
  decide +kernel
def t128329 : CertTree := (.advance 1 3 t164924)
theorem t128329_ok : checkTreeNode 11 72 11 [1,8,3,10,7,0,5,0,4,2] [] [] t128329 = true := by
  dsimp only [t128329, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t164924_ok]
  decide +kernel
def t128328 : CertTree := (.dual 8 [(1,p 0x2a520e3c731458a41842082102),(2,p 0x1084063182108),(2,p 0x318c)] [])
theorem t128328_ok : checkTreeNode 11 72 11 [1,8,3,0,7,0,5,0,4,2] [10] [] t128328 = true := by
  decide +kernel
def t128327 : CertTree := (.branch false t164921 [(1,t164922),(7,t164923)])
theorem t128327_ok : checkTreeNode 11 72 11 [1,0,3,7,9,8,5,0,4,2] [] [] t128327 = true := by
  dsimp only [t128327, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t164921_ok,t164922_ok,t164923_ok]
  decide +kernel
def t128326 : CertTree := (.branch false t164918 [(1,t164919),(7,t164920)])
theorem t128326_ok : checkTreeNode 11 72 11 [1,0,3,7,8,9,5,0,4,2] [] [] t128326 = true := by
  dsimp only [t128326, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t164918_ok,t164919_ok,t164920_ok]
  decide +kernel
def t128325 : CertTree := (.advance 0 3 t164917)
theorem t128325_ok : checkTreeNode 11 72 11 [1,7,3,0,0,9,5,0,4,2] [] [] t128325 = true := by
  dsimp only [t128325, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t164917_ok]
  decide +kernel
def t128324 : CertTree := (.advance 0 3 t164916)
theorem t128324_ok : checkTreeNode 11 72 11 [1,7,3,0,9,0,5,0,4,2] [] [] t128324 = true := by
  dsimp only [t128324, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t164916_ok]
  decide +kernel
def t128323 : CertTree := (.dual 30 [(1,p 0xf1883162882),(2,p 0xd1483122082),(2,p 0x14840e1882),(1,p 0x10840a1082)] [])
theorem t128323_ok : checkTreeNode 11 72 11 [1,0,3,0,8,5,7,10,4,2] [9] [] t128323 = true := by
  decide +kernel
def t128322 : CertTree := (.conflictDup 2 4 4 6)
theorem t128322_ok : checkTreeNode 11 72 11 [1,0,3,10,8,5,7,0,4,2] [9] [] t128322 = true := by
  decide +kernel
def t128321 : CertTree := (.conflictDup 1 3 4 6)
theorem t128321_ok : checkTreeNode 11 72 11 [1,10,3,0,8,5,7,0,4,2] [9] [] t128321 = true := by
  decide +kernel
def t128320 : CertTree := (.dual 30 [(1,p 0x2a520e290610828f1883162882),(2,p 0x15290710830d1483122082),(2,p 0x521014840e1882),(1,p 0x10840a1082)] [])
theorem t128320_ok : checkTreeNode 11 72 11 [1,0,3,0,8,5,7,0,4,2] [10,9] [] t128320 = true := by
  decide +kernel
def t128319 : CertTree := (.conflictDup 4 6 7 10)
theorem t128319_ok : checkTreeNode 11 72 11 [1,0,3,8,10,5,7,9,4,2] [] [] t128319 = true := by
  decide +kernel
def t128318 : CertTree := (.conflictDup 1 3 7 9)
theorem t128318_ok : checkTreeNode 11 72 11 [1,10,3,8,0,5,7,9,4,2] [] [] t128318 = true := by
  decide +kernel
def t128317 : CertTree := (.dual 30 [(1,p 0x22394818a3162882),(2,p 0x1e314814a3122082),(2,p 0xd14a40e1882),(1,p 0x14a50a1082)] [])
theorem t128317_ok : checkTreeNode 11 72 11 [1,0,3,8,0,5,7,9,4,2] [10] [] t128317 = true := by
  decide +kernel
def t128316 : CertTree := (.conflictDup 4 6 7 9)
theorem t128316_ok : checkTreeNode 11 72 11 [1,0,3,8,9,5,7,10,4,2] [] [] t128316 = true := by
  decide +kernel
def t128315 : CertTree := (.conflictDup 1 4 4 7)
theorem t128315_ok : checkTreeNode 11 72 11 [1,10,3,8,9,5,7,0,4,2] [] [] t128315 = true := by
  decide +kernel
def t128314 : CertTree := (.dual 30 [(1,p 0x54a41c520c2105162882),(2,p 0x2a520e2106122082),(2,p 0x29080e1882),(1,p 0xa1082)] [])
theorem t128314_ok : checkTreeNode 11 72 11 [1,0,3,8,9,5,7,0,4,2] [10] [] t128314 = true := by
  decide +kernel
def t128313 : CertTree := (.dual 30 [(1,p 0xf1883162882),(2,p 0xd1483122082),(2,p 0x14840e1882),(1,p 0x10840a1082)] [])
theorem t128313_ok : checkTreeNode 11 72 11 [1,0,3,0,7,5,8,10,4,2] [9] [] t128313 = true := by
  decide +kernel
def t128312 : CertTree := (.conflictDup 2 4 5 7)
theorem t128312_ok : checkTreeNode 11 72 11 [1,0,3,10,7,5,8,0,4,2] [9] [] t128312 = true := by
  decide +kernel
def t128311 : CertTree := (.conflictDup 1 3 5 7)
theorem t128311_ok : checkTreeNode 11 72 11 [1,10,3,0,7,5,8,0,4,2] [9] [] t128311 = true := by
  decide +kernel
def t128310 : CertTree := (.dual 30 [(1,p 0x2a520e290610828f1883162882),(2,p 0x15290710830d1483122082),(2,p 0x521014840e1882),(1,p 0x10840a1082)] [])
theorem t128310_ok : checkTreeNode 11 72 11 [1,0,3,0,7,5,8,0,4,2] [10,9] [] t128310 = true := by
  decide +kernel
def t128309 : CertTree := (.conflictDup 5 7 7 9)
theorem t128309_ok : checkTreeNode 11 72 11 [1,0,3,8,7,5,9,10,4,2] [] [] t128309 = true := by
  decide +kernel
def t128308 : CertTree := (.conflictDup 0 3 5 7)
theorem t128308_ok : checkTreeNode 11 72 11 [1,10,3,8,7,5,9,0,4,2] [] [] t128308 = true := by
  decide +kernel
def t128307 : CertTree := (.dual 30 [(1,p 0x54a41c520c2105162882),(2,p 0x2a520e2106122082),(2,p 0x29080e1882),(1,p 0xa1082)] [])
theorem t128307_ok : checkTreeNode 11 72 11 [1,0,3,8,7,5,9,0,4,2] [10] [] t128307 = true := by
  decide +kernel
def t128306 : CertTree := (.branch false t164913 [(1,t164914),(7,t164915)])
theorem t128306_ok : checkTreeNode 11 72 11 [1,0,3,7,9,5,8,0,4,2] [] [] t128306 = true := by
  dsimp only [t128306, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t164913_ok,t164914_ok,t164915_ok]
  decide +kernel
def t128305 : CertTree := (.branch false t164910 [(1,t164911),(7,t164912)])
theorem t128305_ok : checkTreeNode 11 72 11 [1,0,3,7,8,5,9,0,4,2] [] [] t128305 = true := by
  dsimp only [t128305, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t164910_ok,t164911_ok,t164912_ok]
  decide +kernel
def t128304 : CertTree := (.advance 0 3 t164909)
theorem t128304_ok : checkTreeNode 11 72 11 [1,7,3,0,0,5,9,0,4,2] [] [] t128304 = true := by
  dsimp only [t128304, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t164909_ok]
  decide +kernel
def t128303 : CertTree := (.advance 0 3 t164908)
theorem t128303_ok : checkTreeNode 11 72 11 [1,7,3,0,9,5,0,0,4,2] [] [] t128303 = true := by
  dsimp only [t128303, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t164908_ok]
  decide +kernel
def t88917 : CertTree := (.branch false t128363 [(1,t128364),(3,t128365),(6,t128366)])
theorem t88917_ok : checkTreeNode 11 72 10 [1,0,3,0,8,7,0,5,4,2] [] [] t88917 = true := by
  dsimp only [t88917, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t128363_ok,t128364_ok,t128365_ok,t128366_ok]
  decide +kernel
def t88916 : CertTree := (.branch false t128359 [(1,t128360),(3,t128361),(5,t128362)])
theorem t88916_ok : checkTreeNode 11 72 10 [1,0,3,0,7,0,8,5,4,2] [] [] t88916 = true := by
  dsimp only [t88916, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t128359_ok,t128360_ok,t128361_ok,t128362_ok]
  decide +kernel
def t88915 : CertTree := (.branch false t128355 [(1,t128356),(3,t128357),(6,t128358)])
theorem t88915_ok : checkTreeNode 11 72 10 [1,0,3,0,7,8,0,5,4,2] [] [] t88915 = true := by
  dsimp only [t88915, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t128355_ok,t128356_ok,t128357_ok,t128358_ok]
  decide +kernel
def t88914 : CertTree := (.advance 2 4 t128354)
theorem t88914_ok : checkTreeNode 11 72 10 [1,0,3,7,0,8,0,5,4,2] [] [] t88914 = true := by
  dsimp only [t88914, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t128354_ok]
  decide +kernel
def t88913 : CertTree := (.advance 2 4 t128353)
theorem t88913_ok : checkTreeNode 11 72 10 [1,0,3,7,8,0,0,5,4,2] [] [] t88913 = true := by
  dsimp only [t88913, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t128353_ok]
  decide +kernel
def t88912 : CertTree := (.dual 80 [(3,p 0xf1c83162882),(2,p 0xb14830e1882),(12,p 0xb10830e1882)] [])
theorem t88912_ok : checkTreeNode 11 72 10 [1,0,3,0,8,9,5,7,4,2] [] [] t88912 = true := by
  decide +kernel
def t88911 : CertTree := (.conflictDup 2 4 6 8)
theorem t88911_ok : checkTreeNode 11 72 10 [1,0,3,9,8,0,5,7,4,2] [] [] t88911 = true := by
  decide +kernel
def t88910 : CertTree := (.conflictDup 0 3 7 10)
theorem t88910_ok : checkTreeNode 11 72 10 [1,9,3,0,8,0,5,7,4,2] [] [] t88910 = true := by
  decide +kernel
def t88909 : CertTree := (.dual 30 [(1,p 0xa90628f1883162882),(2,p 0x88e628d1483122082),(2,p 0x1e318a14840e1882),(1,p 0x318c10840a1082)] [])
theorem t88909_ok : checkTreeNode 11 72 10 [1,0,3,0,8,0,5,7,4,2] [9] [] t88909 = true := by
  decide +kernel
def t88908 : CertTree := (.conflictDup 4 6 7 10)
theorem t88908_ok : checkTreeNode 11 72 10 [1,0,3,0,8,7,5,9,4,2] [] [] t88908 = true := by
  decide +kernel
def t88907 : CertTree := (.conflictDup 2 4 5 7)
theorem t88907_ok : checkTreeNode 11 72 10 [1,0,3,9,8,7,5,0,4,2] [] [] t88907 = true := by
  decide +kernel
def t88906 : CertTree := (.conflictDup 1 3 5 7)
theorem t88906_ok : checkTreeNode 11 72 10 [1,9,3,0,8,7,5,0,4,2] [] [] t88906 = true := by
  decide +kernel
def t88905 : CertTree := (.branch false t128349 [(1,t128350),(3,t128351),(7,t128352)])
theorem t88905_ok : checkTreeNode 11 72 10 [1,0,3,0,8,7,5,0,4,2] [9] [] t88905 = true := by
  dsimp only [t88905, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t128349_ok,t128350_ok,t128351_ok,t128352_ok]
  decide +kernel
def t88904 : CertTree := (.branch false t128346 [(1,t128347),(4,t128348)])
theorem t88904_ok : checkTreeNode 11 72 10 [1,0,3,8,0,7,5,9,4,2] [] [] t88904 = true := by
  dsimp only [t88904, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t128346_ok,t128347_ok,t128348_ok]
  decide +kernel
def t88903 : CertTree := (.branch false t128343 [(1,t128344),(7,t128345)])
theorem t88903_ok : checkTreeNode 11 72 10 [1,0,3,8,9,7,5,0,4,2] [] [] t88903 = true := by
  dsimp only [t88903, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t128343_ok,t128344_ok,t128345_ok]
  decide +kernel
def t88902 : CertTree := (.conflictDup 1 3 5 7)
theorem t88902_ok : checkTreeNode 11 72 10 [1,9,3,8,0,7,5,0,4,2] [] [] t88902 = true := by
  decide +kernel
def t88901 : CertTree := (.dual 10003 [(53,p 0x2a520e25061e39481ca31a3082),(263,p 0x2a520e21061e314818a3122082),(947,p 0x2a520e21061e314814a3122082),(53,p 0x2a4a0e21061e314814a3122082),(263,p 0x29081a314814a3122082),(158,p 0x14a50a1082)] [])
theorem t88901_ok : checkTreeNode 11 72 10 [1,0,3,8,0,7,5,0,4,2] [9] [] t88901 = true := by
  decide +kernel
def t88900 : CertTree := (.conflictDup 5 7 7 10)
theorem t88900_ok : checkTreeNode 11 72 10 [1,0,3,0,7,9,5,8,4,2] [] [] t88900 = true := by
  decide +kernel
def t88899 : CertTree := (.conflictDup 2 4 7 9)
theorem t88899_ok : checkTreeNode 11 72 10 [1,0,3,9,7,0,5,8,4,2] [] [] t88899 = true := by
  decide +kernel
def t88898 : CertTree := (.conflictDup 1 3 7 9)
theorem t88898_ok : checkTreeNode 11 72 10 [1,9,3,0,7,0,5,8,4,2] [] [] t88898 = true := by
  decide +kernel
def t88897 : CertTree := (.dual 30 [(1,p 0xa90628f1883162882),(2,p 0x88e628d1483122082),(2,p 0x1e318a14840e1882),(1,p 0x318c10840a1082)] [])
theorem t88897_ok : checkTreeNode 11 72 10 [1,0,3,0,7,0,5,8,4,2] [9] [] t88897 = true := by
  decide +kernel
def t88896 : CertTree := (.conflictDup 4 6 7 10)
theorem t88896_ok : checkTreeNode 11 72 10 [1,0,3,0,7,8,5,9,4,2] [] [] t88896 = true := by
  decide +kernel
def t88895 : CertTree := (.branch false t128340 [(1,t128341),(7,t128342)])
theorem t88895_ok : checkTreeNode 11 72 10 [1,0,3,9,7,8,5,0,4,2] [] [] t88895 = true := by
  dsimp only [t88895, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t128340_ok,t128341_ok,t128342_ok]
  decide +kernel
def t88894 : CertTree := (.conflictDup 0 3 5 7)
theorem t88894_ok : checkTreeNode 11 72 10 [1,9,3,0,7,8,5,0,4,2] [] [] t88894 = true := by
  decide +kernel
def t88893 : CertTree := (.branch false t128336 [(1,t128337),(3,t128338),(7,t128339)])
theorem t88893_ok : checkTreeNode 11 72 10 [1,0,3,0,7,8,5,0,4,2] [9] [] t88893 = true := by
  dsimp only [t88893, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t128336_ok,t128337_ok,t128338_ok,t128339_ok]
  decide +kernel
def t88892 : CertTree := (.conflictDup 3 5 7 10)
theorem t88892_ok : checkTreeNode 11 72 10 [1,0,3,8,7,0,5,9,4,2] [] [] t88892 = true := by
  decide +kernel
def t88891 : CertTree := (.branch false t128333 [(1,t128334),(7,t128335)])
theorem t88891_ok : checkTreeNode 11 72 10 [1,0,3,8,7,9,5,0,4,2] [] [] t88891 = true := by
  dsimp only [t88891, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t128333_ok,t128334_ok,t128335_ok]
  decide +kernel
def t88890 : CertTree := (.advance 0 2 t128332)
theorem t88890_ok : checkTreeNode 11 72 10 [1,9,3,8,7,0,5,0,4,2] [] [] t88890 = true := by
  dsimp only [t88890, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t128332_ok]
  decide +kernel
def t88889 : CertTree := (.dual 30 [(1,p 0x2a520e548314398818c3162882),(2,p 0x15290722398a18c4122082),(2,p 0x14840f18c50e1882),(1,p 0x18c60a1082)] [])
theorem t88889_ok : checkTreeNode 11 72 10 [1,0,3,8,7,0,5,0,4,2] [9] [] t88889 = true := by
  decide +kernel
def t88888 : CertTree := (.branch false t128328 [(3,t128329),(5,t128330),(7,t128331)])
theorem t88888_ok : checkTreeNode 11 72 10 [1,8,3,0,7,0,5,0,4,2] [] [] t88888 = true := by
  dsimp only [t88888, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t128328_ok,t128329_ok,t128330_ok,t128331_ok]
  decide +kernel
def t88887 : CertTree := (.conflictDup 5 7 7 10)
theorem t88887_ok : checkTreeNode 11 72 10 [1,0,3,7,0,9,5,8,4,2] [] [] t88887 = true := by
  decide +kernel
def t88886 : CertTree := (.conflictDup 2 5 6 10)
theorem t88886_ok : checkTreeNode 11 72 10 [1,0,3,7,9,0,5,8,4,2] [] [] t88886 = true := by
  decide +kernel
def t88885 : CertTree := (.conflictDup 1 3 7 9)
theorem t88885_ok : checkTreeNode 11 72 10 [1,9,3,7,0,0,5,8,4,2] [] [] t88885 = true := by
  decide +kernel
def t88884 : CertTree := (.dual 30 [(1,p 0xaa2394818a3162882),(2,p 0x89e314814a3122082),(2,p 0x3cd14a40e1882),(1,p 0xd14a50a1082)] [])
theorem t88884_ok : checkTreeNode 11 72 10 [1,0,3,7,0,0,5,8,4,2] [9] [] t88884 = true := by
  decide +kernel
def t88883 : CertTree := (.conflictDup 5 7 7 9)
theorem t88883_ok : checkTreeNode 11 72 10 [1,0,3,7,0,8,5,9,4,2] [] [] t88883 = true := by
  decide +kernel
def t88882 : CertTree := (.advance 2 4 t128327)
theorem t88882_ok : checkTreeNode 11 72 10 [1,0,3,7,9,8,5,0,4,2] [] [] t88882 = true := by
  dsimp only [t88882, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t128327_ok]
  decide +kernel
def t88881 : CertTree := (.conflictDup 0 3 5 7)
theorem t88881_ok : checkTreeNode 11 72 10 [1,9,3,7,0,8,5,0,4,2] [] [] t88881 = true := by
  decide +kernel
def t88880 : CertTree := (.dual 9999 [(667,p 0x2a520e25061e394814a3162082),(666,p 0x2a520e21061e394814a3122082),(1334,p 0x1084)] [])
theorem t88880_ok : checkTreeNode 11 72 10 [1,0,3,7,0,8,5,0,4,2] [9] [] t88880 = true := by
  decide +kernel
def t88879 : CertTree := (.conflictDup 3 5 7 10)
theorem t88879_ok : checkTreeNode 11 72 10 [1,0,3,7,8,0,5,9,4,2] [] [] t88879 = true := by
  decide +kernel
def t88878 : CertTree := (.advance 2 4 t128326)
theorem t88878_ok : checkTreeNode 11 72 10 [1,0,3,7,8,9,5,0,4,2] [] [] t88878 = true := by
  dsimp only [t88878, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t128326_ok]
  decide +kernel
def t88877 : CertTree := (.conflictDup 0 2 2 4)
theorem t88877_ok : checkTreeNode 11 72 10 [1,9,3,7,8,0,5,0,4,2] [] [] t88877 = true := by
  decide +kernel
def t88876 : CertTree := (.dual 30 [(1,p 0x2a520e548314398818c3162882),(2,p 0x15290722398a18c4122082),(2,p 0x14840f18c50e1882),(1,p 0x18c60a1082)] [])
theorem t88876_ok : checkTreeNode 11 72 10 [1,0,3,7,8,0,5,0,4,2] [9] [] t88876 = true := by
  decide +kernel
def t88875 : CertTree := (.dual 1 [(1,p 0x6962108)] [])
theorem t88875_ok : checkTreeNode 11 72 10 [1,7,3,0,0,0,5,9,4,2] [] [] t88875 = true := by
  decide +kernel
def t88874 : CertTree := (.advance 1 3 t128325)
theorem t88874_ok : checkTreeNode 11 72 10 [1,7,3,0,0,9,5,0,4,2] [] [] t88874 = true := by
  dsimp only [t88874, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t128325_ok]
  decide +kernel
def t88873 : CertTree := (.advance 1 3 t128324)
theorem t88873_ok : checkTreeNode 11 72 10 [1,7,3,0,9,0,5,0,4,2] [] [] t88873 = true := by
  dsimp only [t88873, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t128324_ok]
  decide +kernel
def t88872 : CertTree := (.dual 2 [(2,p 0x21081a294a)] [])
theorem t88872_ok : checkTreeNode 11 72 10 [1,7,3,9,0,0,5,0,4,2] [] [] t88872 = true := by
  decide +kernel
def t88871 : CertTree := (.dual 2 [(1,p 0x21081a5922106),(1,p 0x21081a294a)] [])
theorem t88871_ok : checkTreeNode 11 72 10 [1,7,3,0,0,0,5,0,4,2] [9] [] t88871 = true := by
  decide +kernel
def t88870 : CertTree := (.conflictDup 4 6 7 9)
theorem t88870_ok : checkTreeNode 11 72 10 [1,0,3,0,8,5,7,9,4,2] [] [] t88870 = true := by
  decide +kernel
def t88869 : CertTree := (.conflictDup 2 4 5 7)
theorem t88869_ok : checkTreeNode 11 72 10 [1,0,3,9,8,5,7,0,4,2] [] [] t88869 = true := by
  decide +kernel
def t88868 : CertTree := (.conflictDup 1 3 5 7)
theorem t88868_ok : checkTreeNode 11 72 10 [1,9,3,0,8,5,7,0,4,2] [] [] t88868 = true := by
  decide +kernel
def t88867 : CertTree := (.branch false t128320 [(1,t128321),(3,t128322),(7,t128323)])
theorem t88867_ok : checkTreeNode 11 72 10 [1,0,3,0,8,5,7,0,4,2] [9] [] t88867 = true := by
  dsimp only [t88867, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t128320_ok,t128321_ok,t128322_ok,t128323_ok]
  decide +kernel
def t88866 : CertTree := (.branch false t128317 [(1,t128318),(4,t128319)])
theorem t88866_ok : checkTreeNode 11 72 10 [1,0,3,8,0,5,7,9,4,2] [] [] t88866 = true := by
  dsimp only [t88866, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t128317_ok,t128318_ok,t128319_ok]
  decide +kernel
def t88865 : CertTree := (.branch false t128314 [(1,t128315),(7,t128316)])
theorem t88865_ok : checkTreeNode 11 72 10 [1,0,3,8,9,5,7,0,4,2] [] [] t88865 = true := by
  dsimp only [t88865, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t128314_ok,t128315_ok,t128316_ok]
  decide +kernel
def t88864 : CertTree := (.conflictDup 1 3 5 7)
theorem t88864_ok : checkTreeNode 11 72 10 [1,9,3,8,0,5,7,0,4,2] [] [] t88864 = true := by
  decide +kernel
def t88863 : CertTree := (.dual 10003 [(53,p 0x2a520e25061e39481ca31a3082),(263,p 0x2a520e21061e314818a3122082),(947,p 0x2a520e21061e314814a3122082),(53,p 0x2a4a0e21061e314814a3122082),(263,p 0x29081a314814a3122082),(158,p 0x14a50a1082)] [])
theorem t88863_ok : checkTreeNode 11 72 10 [1,0,3,8,0,5,7,0,4,2] [9] [] t88863 = true := by
  decide +kernel
def t88862 : CertTree := (.conflictDup 5 7 7 9)
theorem t88862_ok : checkTreeNode 11 72 10 [1,0,3,0,7,5,8,9,4,2] [] [] t88862 = true := by
  decide +kernel
def t88861 : CertTree := (.conflictDup 2 4 4 6)
theorem t88861_ok : checkTreeNode 11 72 10 [1,0,3,9,7,5,8,0,4,2] [] [] t88861 = true := by
  decide +kernel
def t88860 : CertTree := (.conflictDup 0 3 5 7)
theorem t88860_ok : checkTreeNode 11 72 10 [1,9,3,0,7,5,8,0,4,2] [] [] t88860 = true := by
  decide +kernel
def t88859 : CertTree := (.branch false t128310 [(1,t128311),(3,t128312),(7,t128313)])
theorem t88859_ok : checkTreeNode 11 72 10 [1,0,3,0,7,5,8,0,4,2] [9] [] t88859 = true := by
  dsimp only [t88859, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t128310_ok,t128311_ok,t128312_ok,t128313_ok]
  decide +kernel
def t88858 : CertTree := (.conflictDup 3 5 7 10)
theorem t88858_ok : checkTreeNode 11 72 10 [1,0,3,8,7,5,0,9,4,2] [] [] t88858 = true := by
  decide +kernel
def t88857 : CertTree := (.branch false t128307 [(1,t128308),(7,t128309)])
theorem t88857_ok : checkTreeNode 11 72 10 [1,0,3,8,7,5,9,0,4,2] [] [] t88857 = true := by
  dsimp only [t88857, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t128307_ok,t128308_ok,t128309_ok]
  decide +kernel
def t88856 : CertTree := (.conflictDup 1 3 4 6)
theorem t88856_ok : checkTreeNode 11 72 10 [1,9,3,8,7,5,0,0,4,2] [] [] t88856 = true := by
  decide +kernel
def t88855 : CertTree := (.dual 30 [(1,p 0x1554a39841ca1ce4162882),(2,p 0xaaa41cc1ce5122082),(2,p 0x54f1ce60e1882),(1,p 0x1ce70a1082)] [])
theorem t88855_ok : checkTreeNode 11 72 10 [1,0,3,8,7,5,0,0,4,2] [9] [] t88855 = true := by
  decide +kernel
def t88854 : CertTree := (.conflictDup 5 7 7 10)
theorem t88854_ok : checkTreeNode 11 72 10 [1,0,3,7,0,5,9,8,4,2] [] [] t88854 = true := by
  decide +kernel
def t88853 : CertTree := (.conflictDup 4 6 7 10)
theorem t88853_ok : checkTreeNode 11 72 10 [1,0,3,7,9,5,0,8,4,2] [] [] t88853 = true := by
  decide +kernel
def t88852 : CertTree := (.conflictDup 1 3 7 9)
theorem t88852_ok : checkTreeNode 11 72 10 [1,9,3,7,0,5,0,8,4,2] [] [] t88852 = true := by
  decide +kernel
def t88851 : CertTree := (.dual 30 [(1,p 0x1528e622394818a3162882),(2,p 0x1520e61e314814a3122082),(2,p 0x78e730d14a40e1882),(1,p 0x39ce14a50a1082)] [])
theorem t88851_ok : checkTreeNode 11 72 10 [1,0,3,7,0,5,0,8,4,2] [9] [] t88851 = true := by
  decide +kernel
def t88850 : CertTree := (.conflictDup 5 7 7 9)
theorem t88850_ok : checkTreeNode 11 72 10 [1,0,3,7,0,5,8,9,4,2] [] [] t88850 = true := by
  decide +kernel
def t88849 : CertTree := (.advance 2 4 t128306)
theorem t88849_ok : checkTreeNode 11 72 10 [1,0,3,7,9,5,8,0,4,2] [] [] t88849 = true := by
  dsimp only [t88849, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t128306_ok]
  decide +kernel
def t88848 : CertTree := (.conflictDup 0 3 5 7)
theorem t88848_ok : checkTreeNode 11 72 10 [1,9,3,7,0,5,8,0,4,2] [] [] t88848 = true := by
  decide +kernel
def t88847 : CertTree := (.dual 9999 [(833,p 0x2a520e25061e314818a3162082),(417,p 0x2a4a0e21061a314818a3122082),(208,p 0x1521071a294814a3122082),(209,p 0x1884)] [])
theorem t88847_ok : checkTreeNode 11 72 10 [1,0,3,7,0,5,8,0,4,2] [9] [] t88847 = true := by
  decide +kernel
def t88846 : CertTree := (.conflictDup 3 5 7 10)
theorem t88846_ok : checkTreeNode 11 72 10 [1,0,3,7,8,5,0,9,4,2] [] [] t88846 = true := by
  decide +kernel
def t88845 : CertTree := (.advance 2 4 t128305)
theorem t88845_ok : checkTreeNode 11 72 10 [1,0,3,7,8,5,9,0,4,2] [] [] t88845 = true := by
  dsimp only [t88845, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t128305_ok]
  decide +kernel
def t88844 : CertTree := (.conflictDup 0 3 4 6)
theorem t88844_ok : checkTreeNode 11 72 10 [1,9,3,7,8,5,0,0,4,2] [] [] t88844 = true := by
  decide +kernel
def t88843 : CertTree := (.dual 30 [(1,p 0x1554a39841ca1ce4162882),(2,p 0xaaa41cc1ce5122082),(2,p 0x54f1ce60e1882),(1,p 0x1ce70a1082)] [])
theorem t88843_ok : checkTreeNode 11 72 10 [1,0,3,7,8,5,0,0,4,2] [9] [] t88843 = true := by
  decide +kernel
def t88842 : CertTree := (.dual 1 [(1,p 0x1ce7162108)] [])
theorem t88842_ok : checkTreeNode 11 72 10 [1,7,3,0,0,5,0,9,4,2] [] [] t88842 = true := by
  decide +kernel
def t88841 : CertTree := (.advance 1 3 t128304)
theorem t88841_ok : checkTreeNode 11 72 10 [1,7,3,0,0,5,9,0,4,2] [] [] t88841 = true := by
  dsimp only [t88841, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t128304_ok]
  decide +kernel
def t88840 : CertTree := (.advance 1 3 t128303)
theorem t88840_ok : checkTreeNode 11 72 10 [1,7,3,0,9,5,0,0,4,2] [] [] t88840 = true := by
  dsimp only [t88840, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t128303_ok]
  decide +kernel
def t88839 : CertTree := (.dual 2 [(2,p 0x44739c294a)] [])
theorem t88839_ok : checkTreeNode 11 72 10 [1,7,3,9,0,5,0,0,4,2] [] [] t88839 = true := by
  decide +kernel
def t88838 : CertTree := (.dual 2 [(1,p 0x44739c5922106),(1,p 0x44739c294a)] [])
theorem t88838_ok : checkTreeNode 11 72 10 [1,7,3,0,0,5,0,0,4,2] [9] [] t88838 = true := by
  decide +kernel
def t53434 : CertTree := (.dual 10000 [(806,p 0x44d1883122082),(968,p 0x34b10830e1882),(323,p 0x34910830e1882)] [])
theorem t53434_ok : checkTreeNode 11 72 9 [1,0,3,0,0,7,8,5,4,2] [] [] t53434 = true := by
  decide +kernel
def t53433 : CertTree := (.advance 7 9 t88917)
theorem t53433_ok : checkTreeNode 11 72 9 [1,0,3,0,8,7,0,5,4,2] [] [] t53433 = true := by
  dsimp only [t53433, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t88917_ok]
  decide +kernel
def t53432 : CertTree := (.conflictDup 2 4 7 10)
theorem t53432_ok : checkTreeNode 11 72 9 [1,0,3,8,0,7,0,5,4,2] [] [] t53432 = true := by
  decide +kernel
def t53431 : CertTree := (.conflictDup 1 3 7 10)
theorem t53431_ok : checkTreeNode 11 72 9 [1,8,3,0,0,7,0,5,4,2] [] [] t53431 = true := by
  decide +kernel
def t53430 : CertTree := (.dual 10000 [(806,p 0x2a51cc44d1883122082),(323,p 0x2239cc34b10830e1882),(645,p 0x39ce34b10830e1882),(323,p 0x39ce34910830e1882)] [])
theorem t53430_ok : checkTreeNode 11 72 9 [1,0,3,0,0,7,0,5,4,2] [8] [] t53430 = true := by
  decide +kernel
def t53429 : CertTree := (.advance 7 9 t88916)
theorem t53429_ok : checkTreeNode 11 72 9 [1,0,3,0,7,0,8,5,4,2] [] [] t53429 = true := by
  dsimp only [t53429, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t88916_ok]
  decide +kernel
def t53428 : CertTree := (.advance 7 9 t88915)
theorem t53428_ok : checkTreeNode 11 72 9 [1,0,3,0,7,8,0,5,4,2] [] [] t53428 = true := by
  dsimp only [t53428, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t88915_ok]
  decide +kernel
def t53427 : CertTree := (.conflictDup 2 4 7 10)
theorem t53427_ok : checkTreeNode 11 72 9 [1,0,3,8,7,0,0,5,4,2] [] [] t53427 = true := by
  decide +kernel
def t53426 : CertTree := (.conflictDup 1 3 7 10)
theorem t53426_ok : checkTreeNode 11 72 9 [1,8,3,0,7,0,0,5,4,2] [] [] t53426 = true := by
  decide +kernel
def t53425 : CertTree := (.dual 10002 [(417,p 0x2a98c628d1883122082),(625,p 0x2a88c628b14830e1882),(833,p 0x2668c628b14830e1882),(417,p 0x2268c628910830e1882),(2083,p 0x318c)] [])
theorem t53425_ok : checkTreeNode 11 72 9 [1,0,3,0,7,0,0,5,4,2] [8] [] t53425 = true := by
  decide +kernel
def t53424 : CertTree := (.dual 8 [(1,p 0x796294814a30e1882),(1,p 0xf14a50e1882),(4,p 0x1a294a)] [])
theorem t53424_ok : checkTreeNode 11 72 9 [1,0,3,7,0,0,8,5,4,2] [] [] t53424 = true := by
  decide +kernel
def t53423 : CertTree := (.advance 7 9 t88914)
theorem t53423_ok : checkTreeNode 11 72 9 [1,0,3,7,0,8,0,5,4,2] [] [] t53423 = true := by
  dsimp only [t53423, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t88914_ok]
  decide +kernel
def t53422 : CertTree := (.advance 7 9 t88913)
theorem t53422_ok : checkTreeNode 11 72 9 [1,0,3,7,8,0,0,5,4,2] [] [] t53422 = true := by
  dsimp only [t53422, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t88913_ok]
  decide +kernel
def t53421 : CertTree := (.conflictDup 1 3 7 10)
theorem t53421_ok : checkTreeNode 11 72 9 [1,8,3,7,0,0,0,5,4,2] [] [] t53421 = true := by
  decide +kernel
def t53420 : CertTree := (.dual 30 [(1,p 0x2aaa2394818a3162882),(2,p 0x2a89e314814a3122082),(2,p 0xf3cd14a40e1882),(1,p 0x3cd14a50a1082)] [])
theorem t53420_ok : checkTreeNode 11 72 9 [1,0,3,7,0,0,0,5,4,2] [8] [] t53420 = true := by
  decide +kernel
def t53419 : CertTree := (.conflictDup 5 7 7 10)
theorem t53419_ok : checkTreeNode 11 72 9 [1,0,3,0,0,8,5,7,4,2] [] [] t53419 = true := by
  decide +kernel
def t53418 : CertTree := (.branch false t88909 [(1,t88910),(3,t88911),(5,t88912)])
theorem t53418_ok : checkTreeNode 11 72 9 [1,0,3,0,8,0,5,7,4,2] [] [] t53418 = true := by
  dsimp only [t53418, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t88909_ok,t88910_ok,t88911_ok,t88912_ok]
  decide +kernel
def t53417 : CertTree := (.conflictDup 2 4 7 9)
theorem t53417_ok : checkTreeNode 11 72 9 [1,0,3,8,0,0,5,7,4,2] [] [] t53417 = true := by
  decide +kernel
def t53416 : CertTree := (.conflictDup 1 3 7 9)
theorem t53416_ok : checkTreeNode 11 72 9 [1,8,3,0,0,0,5,7,4,2] [] [] t53416 = true := by
  decide +kernel
def t53415 : CertTree := (.dual 30 [(1,p 0x1544f1883162882),(2,p 0x113cd1483122082),(2,p 0x3cd14840e1882),(1,p 0x34b10840a1082)] [])
theorem t53415_ok : checkTreeNode 11 72 9 [1,0,3,0,0,0,5,7,4,2] [8] [] t53415 = true := by
  decide +kernel
def t53414 : CertTree := (.conflictDup 5 7 7 9)
theorem t53414_ok : checkTreeNode 11 72 9 [1,0,3,0,0,7,5,8,4,2] [] [] t53414 = true := by
  decide +kernel
def t53413 : CertTree := (.branch false t88905 [(1,t88906),(3,t88907),(7,t88908)])
theorem t53413_ok : checkTreeNode 11 72 9 [1,0,3,0,8,7,5,0,4,2] [] [] t53413 = true := by
  dsimp only [t53413, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t88905_ok,t88906_ok,t88907_ok,t88908_ok]
  decide +kernel
def t53412 : CertTree := (.branch false t88901 [(1,t88902),(4,t88903),(7,t88904)])
theorem t53412_ok : checkTreeNode 11 72 9 [1,0,3,8,0,7,5,0,4,2] [] [] t53412 = true := by
  dsimp only [t53412, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t88901_ok,t88902_ok,t88903_ok,t88904_ok]
  decide +kernel
def t53411 : CertTree := (.conflictDup 0 3 5 7)
theorem t53411_ok : checkTreeNode 11 72 9 [1,8,3,0,0,7,5,0,4,2] [] [] t53411 = true := by
  decide +kernel
def t53410 : CertTree := (.dual 10000 [(1250,p 0x54a41c420c3cd1483122082),(208,p 0x2a420e3c910830e1882),(417,p 0x421034910830e1882)] [])
theorem t53410_ok : checkTreeNode 11 72 9 [1,0,3,0,0,7,5,0,4,2] [8] [] t53410 = true := by
  decide +kernel
def t53409 : CertTree := (.branch false t88897 [(1,t88898),(3,t88899),(5,t88900)])
theorem t53409_ok : checkTreeNode 11 72 9 [1,0,3,0,7,0,5,8,4,2] [] [] t53409 = true := by
  dsimp only [t53409, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t88897_ok,t88898_ok,t88899_ok,t88900_ok]
  decide +kernel
def t53408 : CertTree := (.branch false t88893 [(1,t88894),(3,t88895),(7,t88896)])
theorem t53408_ok : checkTreeNode 11 72 9 [1,0,3,0,7,8,5,0,4,2] [] [] t53408 = true := by
  dsimp only [t53408, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t88893_ok,t88894_ok,t88895_ok,t88896_ok]
  decide +kernel
def t53407 : CertTree := (.branch false t88889 [(1,t88890),(5,t88891),(7,t88892)])
theorem t53407_ok : checkTreeNode 11 72 9 [1,0,3,8,7,0,5,0,4,2] [] [] t53407 = true := by
  dsimp only [t53407, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t88889_ok,t88890_ok,t88891_ok,t88892_ok]
  decide +kernel
def t53406 : CertTree := (.advance 0 2 t88888)
theorem t53406_ok : checkTreeNode 11 72 9 [1,8,3,0,7,0,5,0,4,2] [] [] t53406 = true := by
  dsimp only [t53406, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t88888_ok]
  decide +kernel
def t53405 : CertTree := (.dual 4 [(1,p 0x54841c78e628b14830e1882)] [])
theorem t53405_ok : checkTreeNode 11 72 9 [1,0,3,0,7,0,5,0,4,2] [8] [] t53405 = true := by
  decide +kernel
def t53404 : CertTree := (.branch false t88884 [(1,t88885),(4,t88886),(5,t88887)])
theorem t53404_ok : checkTreeNode 11 72 9 [1,0,3,7,0,0,5,8,4,2] [] [] t53404 = true := by
  dsimp only [t53404, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t88884_ok,t88885_ok,t88886_ok,t88887_ok]
  decide +kernel
def t53403 : CertTree := (.branch false t88880 [(1,t88881),(4,t88882),(7,t88883)])
theorem t53403_ok : checkTreeNode 11 72 9 [1,0,3,7,0,8,5,0,4,2] [] [] t53403 = true := by
  dsimp only [t53403, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t88880_ok,t88881_ok,t88882_ok,t88883_ok]
  decide +kernel
def t53402 : CertTree := (.branch false t88876 [(1,t88877),(5,t88878),(7,t88879)])
theorem t53402_ok : checkTreeNode 11 72 9 [1,0,3,7,8,0,5,0,4,2] [] [] t53402 = true := by
  dsimp only [t53402, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t88876_ok,t88877_ok,t88878_ok,t88879_ok]
  decide +kernel
def t53401 : CertTree := (.dual 1 [(1,p 0x21081a294a)] [])
theorem t53401_ok : checkTreeNode 11 72 9 [1,8,3,7,0,0,5,0,4,2] [] [] t53401 = true := by
  decide +kernel
def t53400 : CertTree := (.dual 30 [(1,p 0x54a41caa2394818a3162882),(2,p 0x54a41c89e314814a3122082),(2,p 0x52103cd14a40e1882),(1,p 0xd14a50a1082)] [])
theorem t53400_ok : checkTreeNode 11 72 9 [1,0,3,7,0,0,5,0,4,2] [8] [] t53400 = true := by
  decide +kernel
def t53399 : CertTree := (.branch false t88871 [(3,t88872),(4,t88873),(5,t88874),(7,t88875)])
theorem t53399_ok : checkTreeNode 11 72 9 [1,7,3,0,0,0,5,0,4,2] [] [] t53399 = true := by
  dsimp only [t53399, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t88871_ok,t88872_ok,t88873_ok,t88874_ok,t88875_ok]
  decide +kernel
def t53398 : CertTree := (.conflictDup 5 7 7 10)
theorem t53398_ok : checkTreeNode 11 72 9 [1,0,3,0,0,5,8,7,4,2] [] [] t53398 = true := by
  decide +kernel
def t53397 : CertTree := (.conflictDup 4 6 7 10)
theorem t53397_ok : checkTreeNode 11 72 9 [1,0,3,0,8,5,0,7,4,2] [] [] t53397 = true := by
  decide +kernel
def t53396 : CertTree := (.conflictDup 2 4 7 9)
theorem t53396_ok : checkTreeNode 11 72 9 [1,0,3,8,0,5,0,7,4,2] [] [] t53396 = true := by
  decide +kernel
def t53395 : CertTree := (.conflictDup 1 3 7 9)
theorem t53395_ok : checkTreeNode 11 72 9 [1,8,3,0,0,5,0,7,4,2] [] [] t53395 = true := by
  decide +kernel
def t53394 : CertTree := (.dual 10000 [(806,p 0x2a51cc44d1883122082),(323,p 0x2239cc34b10830e1882),(645,p 0x39ce34b10830e1882),(323,p 0x39ce34910830e1882)] [])
theorem t53394_ok : checkTreeNode 11 72 9 [1,0,3,0,0,5,0,7,4,2] [8] [] t53394 = true := by
  decide +kernel
def t53393 : CertTree := (.conflictDup 5 7 7 9)
theorem t53393_ok : checkTreeNode 11 72 9 [1,0,3,0,0,5,7,8,4,2] [] [] t53393 = true := by
  decide +kernel
def t53392 : CertTree := (.branch false t88867 [(1,t88868),(3,t88869),(7,t88870)])
theorem t53392_ok : checkTreeNode 11 72 9 [1,0,3,0,8,5,7,0,4,2] [] [] t53392 = true := by
  dsimp only [t53392, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t88867_ok,t88868_ok,t88869_ok,t88870_ok]
  decide +kernel
def t53391 : CertTree := (.branch false t88863 [(1,t88864),(4,t88865),(7,t88866)])
theorem t53391_ok : checkTreeNode 11 72 9 [1,0,3,8,0,5,7,0,4,2] [] [] t53391 = true := by
  dsimp only [t53391, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t88863_ok,t88864_ok,t88865_ok,t88866_ok]
  decide +kernel
def t53390 : CertTree := (.conflictDup 0 3 5 7)
theorem t53390_ok : checkTreeNode 11 72 9 [1,8,3,0,0,5,7,0,4,2] [] [] t53390 = true := by
  decide +kernel
def t53389 : CertTree := (.dual 10 [(1,p 0x54a41c4a0c3cd1883122082),(1,p 0x4a1034910830e1882)] [])
theorem t53389_ok : checkTreeNode 11 72 9 [1,0,3,0,0,5,7,0,4,2] [8] [] t53389 = true := by
  decide +kernel
def t53388 : CertTree := (.conflictDup 4 6 7 9)
theorem t53388_ok : checkTreeNode 11 72 9 [1,0,3,0,7,5,0,8,4,2] [] [] t53388 = true := by
  decide +kernel
def t53387 : CertTree := (.branch false t88859 [(1,t88860),(3,t88861),(7,t88862)])
theorem t53387_ok : checkTreeNode 11 72 9 [1,0,3,0,7,5,8,0,4,2] [] [] t53387 = true := by
  dsimp only [t53387, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t88859_ok,t88860_ok,t88861_ok,t88862_ok]
  decide +kernel
def t53386 : CertTree := (.branch false t88855 [(1,t88856),(6,t88857),(7,t88858)])
theorem t53386_ok : checkTreeNode 11 72 9 [1,0,3,8,7,5,0,0,4,2] [] [] t53386 = true := by
  dsimp only [t53386, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t88855_ok,t88856_ok,t88857_ok,t88858_ok]
  decide +kernel
def t53385 : CertTree := (.conflictDup 0 3 4 6)
theorem t53385_ok : checkTreeNode 11 72 9 [1,8,3,0,7,5,0,0,4,2] [] [] t53385 = true := by
  decide +kernel
def t53384 : CertTree := (.dual 10000 [(714,p 0x55524e60e728d1883122082),(1429,p 0x54f1ce60e728b10830e1882)] [])
theorem t53384_ok : checkTreeNode 11 72 9 [1,0,3,0,7,5,0,0,4,2] [8] [] t53384 = true := by
  decide +kernel
def t53383 : CertTree := (.branch false t88851 [(1,t88852),(4,t88853),(6,t88854)])
theorem t53383_ok : checkTreeNode 11 72 9 [1,0,3,7,0,5,0,8,4,2] [] [] t53383 = true := by
  dsimp only [t53383, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t88851_ok,t88852_ok,t88853_ok,t88854_ok]
  decide +kernel
def t53382 : CertTree := (.branch false t88847 [(1,t88848),(4,t88849),(7,t88850)])
theorem t53382_ok : checkTreeNode 11 72 9 [1,0,3,7,0,5,8,0,4,2] [] [] t53382 = true := by
  dsimp only [t53382, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t88847_ok,t88848_ok,t88849_ok,t88850_ok]
  decide +kernel
def t53381 : CertTree := (.branch false t88843 [(1,t88844),(6,t88845),(7,t88846)])
theorem t53381_ok : checkTreeNode 11 72 9 [1,0,3,7,8,5,0,0,4,2] [] [] t53381 = true := by
  dsimp only [t53381, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t88843_ok,t88844_ok,t88845_ok,t88846_ok]
  decide +kernel
def t53380 : CertTree := (.dual 1 [(1,p 0x44739c294a)] [])
theorem t53380_ok : checkTreeNode 11 72 9 [1,8,3,7,0,5,0,0,4,2] [] [] t53380 = true := by
  decide +kernel
def t53379 : CertTree := (.dual 30 [(1,p 0x55528e622394818a3162882),(2,p 0x55520e61e314814a3122082),(2,p 0x2a78e730d14a40e1882),(1,p 0x39ce14a50a1082)] [])
theorem t53379_ok : checkTreeNode 11 72 9 [1,0,3,7,0,5,0,0,4,2] [8] [] t53379 = true := by
  decide +kernel
def t53378 : CertTree := (.branch false t88838 [(3,t88839),(4,t88840),(6,t88841),(7,t88842)])
theorem t53378_ok : checkTreeNode 11 72 9 [1,7,3,0,0,5,0,0,4,2] [] [] t53378 = true := by
  dsimp only [t53378, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t88838_ok,t88839_ok,t88840_ok,t88841_ok,t88842_ok]
  decide +kernel
def t27400 : CertTree := (.dual 8 [(1,p 0x1334b14830e1882),(1,p 0xf34b14830e1882)] [])
theorem t27400_ok : checkTreeNode 11 72 8 [1,0,3,0,0,0,7,5,4,2] [] [] t27400 = true := by
  decide +kernel
def t27399 : CertTree := (.branch false t53430 [(1,t53431),(3,t53432),(4,t53433),(6,t53434)])
theorem t27399_ok : checkTreeNode 11 72 8 [1,0,3,0,0,7,0,5,4,2] [] [] t27399 = true := by
  dsimp only [t27399, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t53430_ok,t53431_ok,t53432_ok,t53433_ok,t53434_ok]
  decide +kernel
def t27398 : CertTree := (.branch false t53425 [(1,t53426),(3,t53427),(5,t53428),(6,t53429)])
theorem t27398_ok : checkTreeNode 11 72 8 [1,0,3,0,7,0,0,5,4,2] [] [] t27398 = true := by
  dsimp only [t27398, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t53425_ok,t53426_ok,t53427_ok,t53428_ok,t53429_ok]
  decide +kernel
def t27397 : CertTree := (.branch false t53420 [(1,t53421),(4,t53422),(5,t53423),(6,t53424)])
theorem t27397_ok : checkTreeNode 11 72 8 [1,0,3,7,0,0,0,5,4,2] [] [] t27397 = true := by
  dsimp only [t27397, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t53420_ok,t53421_ok,t53422_ok,t53423_ok,t53424_ok]
  decide +kernel
def t27396 : CertTree := (.conflictDup 0 3 7 10)
theorem t27396_ok : checkTreeNode 11 72 8 [1,7,3,0,0,0,0,5,4,2] [] [] t27396 = true := by
  decide +kernel
def t27395 : CertTree := (.dual 10002 [(417,p 0x55334d1883122082),(625,p 0x55134b14830e1882),(833,p 0x4cd34b14830e1882),(417,p 0x44d34910830e1882),(833,p 0x1a294a),(1250,p 0x318c)] [])
theorem t27395_ok : checkTreeNode 11 72 8 [1,0,3,0,0,0,0,5,4,2] [7] [] t27395 = true := by
  decide +kernel
def t27394 : CertTree := (.branch false t53415 [(1,t53416),(3,t53417),(4,t53418),(5,t53419)])
theorem t27394_ok : checkTreeNode 11 72 8 [1,0,3,0,0,0,5,7,4,2] [] [] t27394 = true := by
  dsimp only [t27394, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t53415_ok,t53416_ok,t53417_ok,t53418_ok,t53419_ok]
  decide +kernel
def t27393 : CertTree := (.branch false t53410 [(1,t53411),(3,t53412),(4,t53413),(7,t53414)])
theorem t27393_ok : checkTreeNode 11 72 8 [1,0,3,0,0,7,5,0,4,2] [] [] t27393 = true := by
  dsimp only [t27393, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t53410_ok,t53411_ok,t53412_ok,t53413_ok,t53414_ok]
  decide +kernel
def t27392 : CertTree := (.branch false t53405 [(1,t53406),(3,t53407),(5,t53408),(7,t53409)])
theorem t27392_ok : checkTreeNode 11 72 8 [1,0,3,0,7,0,5,0,4,2] [] [] t27392 = true := by
  dsimp only [t27392, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t53405_ok,t53406_ok,t53407_ok,t53408_ok,t53409_ok]
  decide +kernel
def t27391 : CertTree := (.branch false t53400 [(1,t53401),(4,t53402),(5,t53403),(7,t53404)])
theorem t27391_ok : checkTreeNode 11 72 8 [1,0,3,7,0,0,5,0,4,2] [] [] t27391 = true := by
  dsimp only [t27391, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t53400_ok,t53401_ok,t53402_ok,t53403_ok,t53404_ok]
  decide +kernel
def t27390 : CertTree := (.advance 0 2 t53399)
theorem t27390_ok : checkTreeNode 11 72 8 [1,7,3,0,0,0,5,0,4,2] [] [] t27390 = true := by
  dsimp only [t27390, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t53399_ok]
  decide +kernel
def t27389 : CertTree := (.dual 16 [(2,p 0xa9483913cd1483122082),(1,p 0x12840f34910830e1882)] [])
theorem t27389_ok : checkTreeNode 11 72 8 [1,0,3,0,0,0,5,0,4,2] [7] [] t27389 = true := by
  decide +kernel
def t27388 : CertTree := (.branch false t53394 [(1,t53395),(3,t53396),(4,t53397),(6,t53398)])
theorem t27388_ok : checkTreeNode 11 72 8 [1,0,3,0,0,5,0,7,4,2] [] [] t27388 = true := by
  dsimp only [t27388, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t53394_ok,t53395_ok,t53396_ok,t53397_ok,t53398_ok]
  decide +kernel
def t27387 : CertTree := (.branch false t53389 [(1,t53390),(3,t53391),(4,t53392),(7,t53393)])
theorem t27387_ok : checkTreeNode 11 72 8 [1,0,3,0,0,5,7,0,4,2] [] [] t27387 = true := by
  dsimp only [t27387, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t53389_ok,t53390_ok,t53391_ok,t53392_ok,t53393_ok]
  decide +kernel
def t27386 : CertTree := (.branch false t53384 [(1,t53385),(3,t53386),(6,t53387),(7,t53388)])
theorem t27386_ok : checkTreeNode 11 72 8 [1,0,3,0,7,5,0,0,4,2] [] [] t27386 = true := by
  dsimp only [t27386, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t53384_ok,t53385_ok,t53386_ok,t53387_ok,t53388_ok]
  decide +kernel
def t27385 : CertTree := (.branch false t53379 [(1,t53380),(4,t53381),(6,t53382),(7,t53383)])
theorem t27385_ok : checkTreeNode 11 72 8 [1,0,3,7,0,5,0,0,4,2] [] [] t27385 = true := by
  dsimp only [t27385, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t53379_ok,t53380_ok,t53381_ok,t53382_ok,t53383_ok]
  decide +kernel
def t27384 : CertTree := (.advance 0 2 t53378)
theorem t27384_ok : checkTreeNode 11 72 8 [1,7,3,0,0,5,0,0,4,2] [] [] t27384 = true := by
  dsimp only [t27384, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t53378_ok]
  decide +kernel
def t27383 : CertTree := (.dual 10 [(1,p 0xaaa49cc3cd1883122082),(1,p 0x99e39cc34910830e1882)] [])
theorem t27383_ok : checkTreeNode 11 72 8 [1,0,3,0,0,5,0,0,4,2] [7] [] t27383 = true := by
  decide +kernel
def t11267 : CertTree := (.branch false t27395 [(1,t27396),(3,t27397),(4,t27398),(5,t27399),(6,t27400)])
theorem t11267_ok : checkTreeNode 11 72 7 [1,0,3,0,0,0,0,5,4,2] [] [] t11267 = true := by
  dsimp only [t11267, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t27395_ok,t27396_ok,t27397_ok,t27398_ok,t27399_ok,t27400_ok]
  decide +kernel
def t11266 : CertTree := (.branch false t27389 [(1,t27390),(3,t27391),(4,t27392),(5,t27393),(7,t27394)])
theorem t11266_ok : checkTreeNode 11 72 7 [1,0,3,0,0,0,5,0,4,2] [] [] t11266 = true := by
  dsimp only [t11266, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t27389_ok,t27390_ok,t27391_ok,t27392_ok,t27393_ok,t27394_ok]
  decide +kernel
def t11265 : CertTree := (.branch false t27383 [(1,t27384),(3,t27385),(4,t27386),(6,t27387),(7,t27388)])
theorem t11265_ok : checkTreeNode 11 72 7 [1,0,3,0,0,5,0,0,4,2] [] [] t11265 = true := by
  dsimp only [t11265, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t27383_ok,t27384_ok,t27385_ok,t27386_ok,t27387_ok,t27388_ok]
  decide +kernel
def t3580 : CertTree := (.advance 8 10 t11267)
theorem t3580_ok : checkTreeNode 11 72 6 [1,0,3,0,0,0,0,5,4,2] [] [] t3580 = true := by
  dsimp only [t3580, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t11267_ok]
  decide +kernel
def t3579 : CertTree := (.advance 8 10 t11266)
theorem t3579_ok : checkTreeNode 11 72 6 [1,0,3,0,0,0,5,0,4,2] [] [] t3579 = true := by
  dsimp only [t3579, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t11266_ok]
  decide +kernel
def t3578 : CertTree := (.advance 8 10 t11265)
theorem t3578_ok : checkTreeNode 11 72 6 [1,0,3,0,0,5,0,0,4,2] [] [] t3578 = true := by
  dsimp only [t3578, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t11265_ok]
  decide +kernel
end Pure11L72
