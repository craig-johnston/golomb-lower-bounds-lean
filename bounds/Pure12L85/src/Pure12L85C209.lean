import Pure12L85C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000

namespace Pure12L85
open LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge
open LeapsInBounds.Golomb
def t202768 : CertTree := (.conflictDup 2 5 7 11)
theorem t202768_ok : checkTreeNode 12 85 15 [1,10,7,13,6,0,2,14,4,5,3] [] [] t202768 = true := by
  decide +kernel
def t202767 : CertTree := (.conflictDup 2 4 4 6)
theorem t202767_ok : checkTreeNode 12 85 15 [1,10,7,13,6,14,2,0,4,5,3] [] [] t202767 = true := by
  decide +kernel
def t202766 : CertTree := (.dual 48 [(2,p 0x5cb41c99062873103186),(1,p 0x2e4a0e4473143188),(2,p 0x2e420e4473143188),(3,p 0x1121071e318a),(1,p 0x8420318c)] [])
theorem t202766_ok : checkTreeNode 12 85 15 [1,10,7,13,6,0,2,0,4,5,3] [14] [] t202766 = true := by
  decide +kernel
def t202765 : CertTree := (.conflictDup 2 5 7 11)
theorem t202765_ok : checkTreeNode 12 85 15 [1,10,6,13,7,0,2,14,4,5,3] [] [] t202765 = true := by
  decide +kernel
def t202764 : CertTree := (.conflictDup 1 3 5 7)
theorem t202764_ok : checkTreeNode 12 85 15 [1,10,6,13,7,14,2,0,4,5,3] [] [] t202764 = true := by
  decide +kernel
def t202763 : CertTree := (.dual 48 [(2,p 0x5cb41c99062873103186),(1,p 0x2e4a0e4473143188),(2,p 0x2e420e4473143188),(3,p 0x1121071e318a),(1,p 0x8420318c)] [])
theorem t202763_ok : checkTreeNode 12 85 15 [1,10,6,13,7,0,2,0,4,5,3] [14] [] t202763 = true := by
  decide +kernel
def t189526 : CertTree := (.conflictDup 5 8 8 11)
theorem t189526_ok : checkTreeNode 12 85 14 [1,10,5,0,9,12,2,6,13,4,3] [] [] t189526 = true := by
  decide +kernel
def t189525 : CertTree := (.conflictDup 0 4 4 8)
theorem t189525_ok : checkTreeNode 12 85 14 [1,10,5,13,9,12,2,6,0,4,3] [] [] t189525 = true := by
  decide +kernel
def t189524 : CertTree := (.dual 48 [(2,p 0x172d2816938949878c41852082902),(1,p 0xb96940949c68a41842082102),(2,p 0x5cb4a068841842082102),(3,p 0xb4a42908),(1,p 0x2108)] [])
theorem t189524_ok : checkTreeNode 12 85 14 [1,10,5,0,9,12,2,6,0,4,3] [13] [] t189524 = true := by
  decide +kernel
def t189523 : CertTree := (.conflictDup 2 4 8 10)
theorem t189523_ok : checkTreeNode 12 85 14 [1,10,5,12,9,0,2,6,13,4,3] [] [] t189523 = true := by
  decide +kernel
def t189522 : CertTree := (.conflictDup 3 5 5 8)
theorem t189522_ok : checkTreeNode 12 85 14 [1,10,5,12,9,13,2,6,0,4,3] [] [] t189522 = true := by
  decide +kernel
def t189521 : CertTree := (.dual 48 [(2,p 0xb96940b49c99062873103186),(1,p 0x5cb4a04a4e4473143188),(2,p 0x2e5a504473143188),(3,p 0x2d291e318a),(1,p 0x318c)] [])
theorem t189521_ok : checkTreeNode 12 85 14 [1,10,5,12,9,0,2,6,0,4,3] [13] [] t189521 = true := by
  decide +kernel
def t189520 : CertTree := (.conflictDup 2 5 7 11)
theorem t189520_ok : checkTreeNode 12 85 14 [1,10,5,9,12,0,2,6,13,4,3] [] [] t189520 = true := by
  decide +kernel
def t189519 : CertTree := (.conflictDup 3 5 5 8)
theorem t189519_ok : checkTreeNode 12 85 14 [1,10,5,9,12,13,2,6,0,4,3] [] [] t189519 = true := by
  decide +kernel
def t189518 : CertTree := (.dual 48 [(2,p 0xb96940b49c99062873103186),(1,p 0x5cb4a04a4e4473143188),(2,p 0x2e5a504473143188),(3,p 0x2d291e318a),(1,p 0x318c)] [])
theorem t189518_ok : checkTreeNode 12 85 14 [1,10,5,9,12,0,2,6,0,4,3] [13] [] t189518 = true := by
  decide +kernel
def t189387 : CertTree := (.conflictDup 1 3 7 9)
theorem t189387_ok : checkTreeNode 12 85 14 [1,10,7,0,6,0,2,13,4,5,3] [] [] t189387 = true := by
  decide +kernel
def t189386 : CertTree := (.dual 4 [(1,p 0x132507162106)] [])
theorem t189386_ok : checkTreeNode 12 85 14 [1,10,7,0,6,13,2,0,4,5,3] [] [] t189386 = true := by
  decide +kernel
def t189385 : CertTree := (.branch false t202766 [(5,t202767),(7,t202768)])
theorem t189385_ok : checkTreeNode 12 85 14 [1,10,7,13,6,0,2,0,4,5,3] [] [] t189385 = true := by
  dsimp only [t189385, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t202766_ok,t202767_ok,t202768_ok]
  decide +kernel
def t189384 : CertTree := (.dual 48 [(2,p 0x2e5a0e4c831478c41852082902),(1,p 0x2e4a0e44731468a41842082102),(2,p 0x2e420e44731468841842082102),(3,p 0x22420e3c63142908),(1,p 0x1084063182108)] [])
theorem t189384_ok : checkTreeNode 12 85 14 [1,10,7,0,6,0,2,0,4,5,3] [13] [] t189384 = true := by
  decide +kernel
def t189383 : CertTree := (.conflictDup 0 3 7 9)
theorem t189383_ok : checkTreeNode 12 85 14 [1,10,6,0,7,0,2,13,4,5,3] [] [] t189383 = true := by
  decide +kernel
def t189382 : CertTree := (.dual 4 [(1,p 0x132507162106)] [])
theorem t189382_ok : checkTreeNode 12 85 14 [1,10,6,0,7,13,2,0,4,5,3] [] [] t189382 = true := by
  decide +kernel
def t189381 : CertTree := (.branch false t202763 [(5,t202764),(7,t202765)])
theorem t189381_ok : checkTreeNode 12 85 14 [1,10,6,13,7,0,2,0,4,5,3] [] [] t189381 = true := by
  dsimp only [t189381, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t202763_ok,t202764_ok,t202765_ok]
  decide +kernel
def t189380 : CertTree := (.dual 48 [(2,p 0x2e5a0e4c831478c41852082902),(1,p 0x2e4a0e44731468a41842082102),(2,p 0x2e420e44731468841842082102),(3,p 0x22420e3c63142908),(1,p 0x1084063182108)] [])
theorem t189380_ok : checkTreeNode 12 85 14 [1,10,6,0,7,0,2,0,4,5,3] [13] [] t189380 = true := by
  decide +kernel
def t163120 : CertTree := (.conflictDup 0 3 8 10)
theorem t163120_ok : checkTreeNode 12 85 13 [1,10,5,0,9,0,2,6,12,4,3] [] [] t163120 = true := by
  decide +kernel
def t163119 : CertTree := (.branch false t189524 [(3,t189525),(8,t189526)])
theorem t163119_ok : checkTreeNode 12 85 13 [1,10,5,0,9,12,2,6,0,4,3] [] [] t163119 = true := by
  dsimp only [t163119, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t189524_ok,t189525_ok,t189526_ok]
  decide +kernel
def t163118 : CertTree := (.branch false t189521 [(5,t189522),(8,t189523)])
theorem t163118_ok : checkTreeNode 12 85 13 [1,10,5,12,9,0,2,6,0,4,3] [] [] t163118 = true := by
  dsimp only [t163118, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t189521_ok,t189522_ok,t189523_ok]
  decide +kernel
def t163117 : CertTree := (.dual 48 [(2,p 0x5cb4a05a4e4c831478c41852082902),(1,p 0x5cb4a04a4e44731468a41842082102),(2,p 0x2e5a5044731468841842082102),(3,p 0x5a523c63142908),(1,p 0x63182108)] [])
theorem t163117_ok : checkTreeNode 12 85 13 [1,10,5,0,9,0,2,6,0,4,3] [12] [] t163117 = true := by
  decide +kernel
def t163116 : CertTree := (.conflictDup 0 3 8 10)
theorem t163116_ok : checkTreeNode 12 85 13 [1,10,5,9,0,0,2,6,12,4,3] [] [] t163116 = true := by
  decide +kernel
def t163115 : CertTree := (.conflictDup 2 4 5 7)
theorem t163115_ok : checkTreeNode 12 85 13 [1,10,5,9,0,12,2,6,0,4,3] [] [] t163115 = true := by
  decide +kernel
def t163114 : CertTree := (.branch false t189518 [(5,t189519),(8,t189520)])
theorem t163114_ok : checkTreeNode 12 85 13 [1,10,5,9,12,0,2,6,0,4,3] [] [] t163114 = true := by
  dsimp only [t163114, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t189518_ok,t189519_ok,t189520_ok]
  decide +kernel
def t163113 : CertTree := (.dual 48 [(2,p 0x5cb4a05a4e4d11ca40c51852882942),(1,p 0x172d281293913c62902946),(2,p 0x5cb4a089e3148),(3,p 0xb4a479a2948),(1,p 0x1a294a)] [])
theorem t163113_ok : checkTreeNode 12 85 13 [1,10,5,9,0,0,2,6,0,4,3] [12] [] t163113 = true := by
  decide +kernel
def t163112 : CertTree := (.conflictDup 0 3 8 10)
theorem t163112_ok : checkTreeNode 12 85 13 [1,10,5,9,0,6,2,0,12,4,3] [] [] t163112 = true := by
  decide +kernel
def t163111 : CertTree := (.conflictDup 2 4 6 8)
theorem t163111_ok : checkTreeNode 12 85 13 [1,10,5,9,0,6,2,12,0,4,3] [] [] t163111 = true := by
  decide +kernel
def t163110 : CertTree := (.dual 5 [(1,p 0x174c841c420c),(1,p 0x264210)] [])
theorem t163110_ok : checkTreeNode 12 85 13 [1,10,5,9,12,6,2,0,0,4,3] [] [] t163110 = true := by
  decide +kernel
def t163109 : CertTree := (.dual 48 [(2,p 0x5d72d071283111ca40c51852882942),(1,p 0x175c941c420c3c62902946),(2,p 0xbae420e21061e3148),(3,p 0x5d121071a2948),(1,p 0x8420294a)] [])
theorem t163109_ok : checkTreeNode 12 85 13 [1,10,5,9,0,6,2,0,0,4,3] [12] [] t163109 = true := by
  decide +kernel
def t163108 : CertTree := (.dual 48 [(2,p 0x22394818a3162882),(1,p 0x1e314814a3122082),(2,p 0xf18a4122082),(3,p 0xd14a40e1882),(1,p 0x14a50a1082)] [])
theorem t163108_ok : checkTreeNode 12 85 13 [1,0,5,6,0,8,2,12,9,4,3] [] [] t163108 = true := by
  decide +kernel
def t163107 : CertTree := (.dual 48 [(2,p 0x5cb41c4a0c2105162882),(1,p 0x2e4a0e2106122082),(2,p 0x2e420e2106122082),(3,p 0x1121070e1882),(1,p 0x21080a1082)] [])
theorem t163107_ok : checkTreeNode 12 85 13 [1,0,5,6,12,8,2,0,9,4,3] [] [] t163107 = true := by
  decide +kernel
def t163106 : CertTree := (.conflictDup 0 2 8 10)
theorem t163106_ok : checkTreeNode 12 85 13 [1,12,5,6,0,8,2,0,9,4,3] [] [] t163106 = true := by
  decide +kernel
def t163105 : CertTree := (.dual 48 [(2,p 0x2e5a0e250622394818a3162882),(1,p 0x2e4a0e21061e314814a3122082),(2,p 0x17210710830f18a4122082),(3,p 0x890838d14a40e1882),(1,p 0x421014a50a1082)] [])
theorem t163105_ok : checkTreeNode 12 85 13 [1,0,5,6,0,8,2,0,9,4,3] [12] [] t163105 = true := by
  decide +kernel
def t162964 : CertTree := (.branch false t189384 [(3,t189385),(5,t189386),(7,t189387)])
theorem t162964_ok : checkTreeNode 12 85 13 [1,10,7,0,6,0,2,0,4,5,3] [] [] t162964 = true := by
  dsimp only [t162964, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t189384_ok,t189385_ok,t189386_ok,t189387_ok]
  decide +kernel
def t162963 : CertTree := (.branch false t189380 [(3,t189381),(5,t189382),(7,t189383)])
theorem t162963_ok : checkTreeNode 12 85 13 [1,10,6,0,7,0,2,0,4,5,3] [] [] t162963 = true := by
  dsimp only [t162963, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t189380_ok,t189381_ok,t189382_ok,t189383_ok]
  decide +kernel
def t125205 : CertTree := (.branch false t163117 [(3,t163118),(5,t163119),(8,t163120)])
theorem t125205_ok : checkTreeNode 12 85 12 [1,10,5,0,9,0,2,6,0,4,3] [] [] t125205 = true := by
  dsimp only [t125205, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t163117_ok,t163118_ok,t163119_ok,t163120_ok]
  decide +kernel
def t125204 : CertTree := (.branch false t163113 [(4,t163114),(5,t163115),(8,t163116)])
theorem t125204_ok : checkTreeNode 12 85 12 [1,10,5,9,0,0,2,6,0,4,3] [] [] t125204 = true := by
  dsimp only [t125204, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t163113_ok,t163114_ok,t163115_ok,t163116_ok]
  decide +kernel
def t125203 : CertTree := (.conflictDup 6 8 8 10)
theorem t125203_ok : checkTreeNode 12 85 12 [1,0,5,10,0,6,2,11,9,4,3] [] [] t125203 = true := by
  decide +kernel
def t125202 : CertTree := (.dual 10000 [(547,p 0x5cb41c4a0c2105162882),(117,p 0x5cb41c420c2105162882),(78,p 0x2e5a0e2106122082),(1055,p 0x1121070e1882)] [])
theorem t125202_ok : checkTreeNode 12 85 12 [1,0,5,10,11,6,2,0,9,4,3] [] [] t125202 = true := by
  decide +kernel
def t125201 : CertTree := (.conflictDup 1 3 8 11)
theorem t125201_ok : checkTreeNode 12 85 12 [1,11,5,10,0,6,2,0,9,4,3] [] [] t125201 = true := by
  decide +kernel
def t125200 : CertTree := (.dual 48 [(2,p 0x2e5a0e250622394818a3162882),(1,p 0x2e4a0e21061e314814a3122082),(2,p 0x17210710830f18a4122082),(3,p 0x890838d14a40e1882),(1,p 0x421014a50a1082)] [])
theorem t125200_ok : checkTreeNode 12 85 12 [1,0,5,10,0,6,2,0,9,4,3] [11] [] t125200 = true := by
  decide +kernel
def t125199 : CertTree := (.branch false t163109 [(4,t163110),(7,t163111),(8,t163112)])
theorem t125199_ok : checkTreeNode 12 85 12 [1,10,5,9,0,6,2,0,0,4,3] [] [] t125199 = true := by
  dsimp only [t125199, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t163109_ok,t163110_ok,t163111_ok,t163112_ok]
  decide +kernel
def t125198 : CertTree := (.dual 6 [(1,p 0x44831458a41842082102)] [])
theorem t125198_ok : checkTreeNode 12 85 12 [1,8,5,0,6,0,2,10,11,4,3] [] [] t125198 = true := by
  decide +kernel
def t125197 : CertTree := (.conflictDup 1 3 5 7)
theorem t125197_ok : checkTreeNode 12 85 12 [1,8,5,0,6,11,2,10,0,4,3] [] [] t125197 = true := by
  decide +kernel
def t125196 : CertTree := (.dual 10000 [(556,p 0xb96940b49c89062873103986),(555,p 0x5cb4a05a4e4483143988)] [])
theorem t125196_ok : checkTreeNode 12 85 12 [1,8,5,11,6,0,2,10,0,4,3] [] [] t125196 = true := by
  decide +kernel
def t125195 : CertTree := (.dual 48 [(2,p 0x5cb4a05a4e4c831478c41852082902),(1,p 0x5cb4a04a4e44731468a41842082102),(2,p 0x2e5a5044731468841842082102),(3,p 0x5a523c63142908),(1,p 0x63182108)] [])
theorem t125195_ok : checkTreeNode 12 85 12 [1,8,5,0,6,0,2,10,0,4,3] [11] [] t125195 = true := by
  decide +kernel
def t125194 : CertTree := (.branch false t163105 [(1,t163106),(4,t163107),(7,t163108)])
theorem t125194_ok : checkTreeNode 12 85 12 [1,0,5,6,0,8,2,0,9,4,3] [] [] t125194 = true := by
  dsimp only [t125194, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t163105_ok,t163106_ok,t163107_ok,t163108_ok]
  decide +kernel
def t125062 : CertTree := (.conflictDup 2 5 7 11)
theorem t125062_ok : checkTreeNode 12 85 12 [1,0,7,10,6,0,2,11,4,5,3] [] [] t125062 = true := by
  decide +kernel
def t125061 : CertTree := (.conflictDup 2 4 4 6)
theorem t125061_ok : checkTreeNode 12 85 12 [1,0,7,10,6,11,2,0,4,5,3] [] [] t125061 = true := by
  decide +kernel
def t125060 : CertTree := (.conflictDup 0 2 8 11)
theorem t125060_ok : checkTreeNode 12 85 12 [1,11,7,10,6,0,2,0,4,5,3] [] [] t125060 = true := by
  decide +kernel
def t125059 : CertTree := (.dual 48 [(2,p 0x2e5a0e4c8314398818c3162882),(1,p 0x17250722398a18c4122082),(2,p 0x17210722398a18c4122082),(3,p 0x890838f18c50e1882),(1,p 0x421018c60a1082)] [])
theorem t125059_ok : checkTreeNode 12 85 12 [1,0,7,10,6,0,2,0,4,5,3] [11] [] t125059 = true := by
  decide +kernel
def t125058 : CertTree := (.advance 8 11 t162964)
theorem t125058_ok : checkTreeNode 12 85 12 [1,10,7,0,6,0,2,0,4,5,3] [] [] t125058 = true := by
  dsimp only [t125058, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t162964_ok]
  decide +kernel
def t125057 : CertTree := (.conflictDup 2 5 7 11)
theorem t125057_ok : checkTreeNode 12 85 12 [1,0,6,10,7,0,2,11,4,5,3] [] [] t125057 = true := by
  decide +kernel
def t125056 : CertTree := (.dual 9998 [(833,p 0x5cb41c520c2105162882),(1667,p 0xa1082)] [])
theorem t125056_ok : checkTreeNode 12 85 12 [1,0,6,10,7,11,2,0,4,5,3] [] [] t125056 = true := by
  decide +kernel
def t125055 : CertTree := (.conflictDup 0 2 8 11)
theorem t125055_ok : checkTreeNode 12 85 12 [1,11,6,10,7,0,2,0,4,5,3] [] [] t125055 = true := by
  decide +kernel
def t125054 : CertTree := (.dual 48 [(2,p 0x2e5a0e4c8314398818c3162882),(1,p 0x17250722398a18c4122082),(2,p 0x17210722398a18c4122082),(3,p 0x890838f18c50e1882),(1,p 0x421018c60a1082)] [])
theorem t125054_ok : checkTreeNode 12 85 12 [1,0,6,10,7,0,2,0,4,5,3] [11] [] t125054 = true := by
  decide +kernel
def t125053 : CertTree := (.advance 8 11 t162963)
theorem t125053_ok : checkTreeNode 12 85 12 [1,10,6,0,7,0,2,0,4,5,3] [] [] t125053 = true := by
  dsimp only [t125053, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t162963_ok]
  decide +kernel
def t88290 : CertTree := (.dual 48 [(2,p 0x990628f1883162882),(1,p 0x88e628d1483122082),(2,p 0x88e628d1083122082),(3,p 0x1e318a14840e1882),(1,p 0x318c10840a1082)] [])
theorem t88290_ok : checkTreeNode 12 85 11 [1,0,5,0,9,0,2,6,10,4,3] [] [] t88290 = true := by
  decide +kernel
def t88289 : CertTree := (.dual 9998 [(769,p 0x5cb4a05a4e2d261292911c83162882),(1923,p 0xa1082)] [])
theorem t88289_ok : checkTreeNode 12 85 11 [1,0,5,0,9,10,2,6,0,4,3] [] [] t88289 = true := by
  decide +kernel
def t88288 : CertTree := (.dual 10 [(1,p 0x5cb4a05a4e4c8314398818c3162882)] [])
theorem t88288_ok : checkTreeNode 12 85 11 [1,0,5,10,9,0,2,6,0,4,3] [] [] t88288 = true := by
  decide +kernel
def t88287 : CertTree := (.advance 0 2 t125205)
theorem t88287_ok : checkTreeNode 12 85 11 [1,10,5,0,9,0,2,6,0,4,3] [] [] t88287 = true := by
  dsimp only [t88287, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t125205_ok]
  decide +kernel
def t88286 : CertTree := (.dual 48 [(2,p 0xb96940b49c990628f1883162882),(1,p 0xb96940949c88e628d1483122082),(2,p 0x5cb4a088e628d1083122082),(3,p 0x2d291e318a14840e1882),(1,p 0x318c10840a1082)] [])
theorem t88286_ok : checkTreeNode 12 85 11 [1,0,5,0,9,0,2,6,0,4,3] [10] [] t88286 = true := by
  decide +kernel
def t88285 : CertTree := (.conflictDup 2 4 8 10)
theorem t88285_ok : checkTreeNode 12 85 11 [1,0,5,9,0,0,2,6,10,4,3] [] [] t88285 = true := by
  decide +kernel
def t88284 : CertTree := (.dual 10000 [(385,p 0x5cb4a05a4e2d262241481ca3162882),(384,p 0x5cb4a05a4e29262239481ca3122082),(1154,p 0x4a5214a50e1882)] [])
theorem t88284_ok : checkTreeNode 12 85 11 [1,0,5,9,0,10,2,6,0,4,3] [] [] t88284 = true := by
  decide +kernel
def t88283 : CertTree := (.dual 10 [(1,p 0x5cb4a05a4e4c8314398818c3162882)] [])
theorem t88283_ok : checkTreeNode 12 85 11 [1,0,5,9,10,0,2,6,0,4,3] [] [] t88283 = true := by
  decide +kernel
def t88282 : CertTree := (.advance 0 2 t125204)
theorem t88282_ok : checkTreeNode 12 85 11 [1,10,5,9,0,0,2,6,0,4,3] [] [] t88282 = true := by
  dsimp only [t88282, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t125204_ok]
  decide +kernel
def t88281 : CertTree := (.dual 48 [(2,p 0xb96940b49c9a2394818a3162882),(1,p 0xb96940949c89e314814a3122082),(2,p 0x2e5a5044f18a4122082),(3,p 0x5a523cd14a40e1882),(1,p 0xd14a50a1082)] [])
theorem t88281_ok : checkTreeNode 12 85 11 [1,0,5,9,0,0,2,6,0,4,3] [10] [] t88281 = true := by
  decide +kernel
def t88280 : CertTree := (.dual 48 [(2,p 0x44f1883162882),(1,p 0x3cd1483122082),(2,p 0x3cd1083122082),(3,p 0xd14840e1882),(1,p 0xb10840a1082)] [])
theorem t88280_ok : checkTreeNode 12 85 11 [1,0,5,0,0,6,2,10,9,4,3] [] [] t88280 = true := by
  decide +kernel
def t88279 : CertTree := (.conflictDup 4 6 8 11)
theorem t88279_ok : checkTreeNode 12 85 11 [1,0,5,0,10,6,2,0,9,4,3] [] [] t88279 = true := by
  decide +kernel
def t88278 : CertTree := (.branch false t125200 [(1,t125201),(4,t125202),(7,t125203)])
theorem t88278_ok : checkTreeNode 12 85 11 [1,0,5,10,0,6,2,0,9,4,3] [] [] t88278 = true := by
  dsimp only [t88278, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t125200_ok,t125201_ok,t125202_ok,t125203_ok]
  decide +kernel
def t88277 : CertTree := (.conflictDup 0 3 8 11)
theorem t88277_ok : checkTreeNode 12 85 11 [1,10,5,0,0,6,2,0,9,4,3] [] [] t88277 = true := by
  decide +kernel
def t88276 : CertTree := (.dual 48 [(2,p 0x5cb41c4a0c44f1883162882),(1,p 0x5c941c420c3cd1483122082),(2,p 0x5c841c420c3cd1083122082),(3,p 0x890838d14840e1882),(1,p 0x10840b10840a1082)] [])
theorem t88276_ok : checkTreeNode 12 85 11 [1,0,5,0,0,6,2,0,9,4,3] [10] [] t88276 = true := by
  decide +kernel
def t88275 : CertTree := (.conflictDup 2 4 8 10)
theorem t88275_ok : checkTreeNode 12 85 11 [1,0,5,9,0,6,2,0,10,4,3] [] [] t88275 = true := by
  decide +kernel
def t88274 : CertTree := (.dual 10000 [(385,p 0x5cb4a05a4e2d262241481ca3162882),(384,p 0x5cb4a05a4e29262239481ca3122082),(1154,p 0x4a5214a50e1882)] [])
theorem t88274_ok : checkTreeNode 12 85 11 [1,0,5,9,0,6,2,10,0,4,3] [] [] t88274 = true := by
  decide +kernel
def t88273 : CertTree := (.dual 48 [(2,p 0x175cb41c4a0c2105162882),(1,p 0xbae4a0e2106122082),(2,p 0xbae420e2106122082),(3,p 0x5d121070e1882),(1,p 0x21080a1082)] [])
theorem t88273_ok : checkTreeNode 12 85 11 [1,0,5,9,10,6,2,0,0,4,3] [] [] t88273 = true := by
  decide +kernel
def t88272 : CertTree := (.advance 0 2 t125199)
theorem t88272_ok : checkTreeNode 12 85 11 [1,10,5,9,0,6,2,0,0,4,3] [] [] t88272 = true := by
  dsimp only [t88272, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t125199_ok]
  decide +kernel
def t88271 : CertTree := (.dual 48 [(2,p 0xbae5a0e250622394818a3162882),(1,p 0xbae4a0e21061e314814a3122082),(2,p 0x5d7210710830f18a4122082),(3,p 0x2e890838d14a40e1882),(1,p 0x421014a50a1082)] [])
theorem t88271_ok : checkTreeNode 12 85 11 [1,0,5,9,0,6,2,0,0,4,3] [10] [] t88271 = true := by
  decide +kernel
def t88270 : CertTree := (.conflictDup 0 3 8 10)
theorem t88270_ok : checkTreeNode 12 85 11 [1,8,5,0,6,0,2,0,10,4,3] [] [] t88270 = true := by
  decide +kernel
def t88269 : CertTree := (.branch false t125195 [(3,t125196),(5,t125197),(8,t125198)])
theorem t88269_ok : checkTreeNode 12 85 11 [1,8,5,0,6,0,2,10,0,4,3] [] [] t88269 = true := by
  dsimp only [t88269, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t125195_ok,t125196_ok,t125197_ok,t125198_ok]
  decide +kernel
def t88268 : CertTree := (.dual 4 [(1,p 0x5d12107162106),(1,p 0x1344841c2108)] [])
theorem t88268_ok : checkTreeNode 12 85 11 [1,8,5,0,6,10,2,0,0,4,3] [] [] t88268 = true := by
  decide +kernel
def t88267 : CertTree := (.dual 9999 [(833,p 0x175cb41c89062873103186),(834,p 0x5d121071e318a)] [])
theorem t88267_ok : checkTreeNode 12 85 11 [1,8,5,10,6,0,2,0,0,4,3] [] [] t88267 = true := by
  decide +kernel
def t88266 : CertTree := (.dual 48 [(2,p 0xbae5a0e4c831478c41852082902),(1,p 0xbae4a0e44731468a41842082102),(2,p 0xbae420e44731468841842082102),(3,p 0xba2420e3c63142908),(1,p 0x1084063182108)] [])
theorem t88266_ok : checkTreeNode 12 85 11 [1,8,5,0,6,0,2,0,0,4,3] [10] [] t88266 = true := by
  decide +kernel
def t88265 : CertTree := (.advance 2 4 t125194)
theorem t88265_ok : checkTreeNode 12 85 11 [1,0,5,6,0,8,2,0,9,4,3] [] [] t88265 = true := by
  dsimp only [t88265, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t125194_ok]
  decide +kernel
def t88188 : CertTree := (.conflictDup 6 8 8 11)
theorem t88188_ok : checkTreeNode 12 85 11 [1,0,7,0,6,0,2,10,4,5,3] [] [] t88188 = true := by
  decide +kernel
def t88187 : CertTree := (.conflictDup 5 7 8 11)
theorem t88187_ok : checkTreeNode 12 85 11 [1,0,7,0,6,10,2,0,4,5,3] [] [] t88187 = true := by
  decide +kernel
def t88186 : CertTree := (.branch false t125059 [(1,t125060),(5,t125061),(7,t125062)])
theorem t88186_ok : checkTreeNode 12 85 11 [1,0,7,10,6,0,2,0,4,5,3] [] [] t88186 = true := by
  dsimp only [t88186, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t125059_ok,t125060_ok,t125061_ok,t125062_ok]
  decide +kernel
def t88185 : CertTree := (.advance 0 2 t125058)
theorem t88185_ok : checkTreeNode 12 85 11 [1,10,7,0,6,0,2,0,4,5,3] [] [] t88185 = true := by
  dsimp only [t88185, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t125058_ok]
  decide +kernel
def t88184 : CertTree := (.dual 48 [(2,p 0x5cb41c990628f1883162882),(1,p 0x5c941c88e628d1483122082),(2,p 0x5c841c88e628d1083122082),(3,p 0x1121071e318a14840e1882),(1,p 0x8420318c10840a1082)] [])
theorem t88184_ok : checkTreeNode 12 85 11 [1,0,7,0,6,0,2,0,4,5,3] [10] [] t88184 = true := by
  decide +kernel
def t88183 : CertTree := (.conflictDup 6 8 8 11)
theorem t88183_ok : checkTreeNode 12 85 11 [1,0,6,0,7,0,2,10,4,5,3] [] [] t88183 = true := by
  decide +kernel
def t88182 : CertTree := (.conflictDup 5 7 8 11)
theorem t88182_ok : checkTreeNode 12 85 11 [1,0,6,0,7,10,2,0,4,5,3] [] [] t88182 = true := by
  decide +kernel
def t88181 : CertTree := (.branch false t125054 [(1,t125055),(5,t125056),(7,t125057)])
theorem t88181_ok : checkTreeNode 12 85 11 [1,0,6,10,7,0,2,0,4,5,3] [] [] t88181 = true := by
  dsimp only [t88181, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t125054_ok,t125055_ok,t125056_ok,t125057_ok]
  decide +kernel
def t88180 : CertTree := (.advance 0 2 t125053)
theorem t88180_ok : checkTreeNode 12 85 11 [1,10,6,0,7,0,2,0,4,5,3] [] [] t88180 = true := by
  dsimp only [t88180, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t125053_ok]
  decide +kernel
def t88179 : CertTree := (.dual 48 [(2,p 0x5cb41c990628f1883162882),(1,p 0x5c941c88e628d1483122082),(2,p 0x5c841c88e628d1083122082),(3,p 0x1121071e318a14840e1882),(1,p 0x8420318c10840a1082)] [])
theorem t88179_ok : checkTreeNode 12 85 11 [1,0,6,0,7,0,2,0,4,5,3] [10] [] t88179 = true := by
  decide +kernel
def t52372 : CertTree := (.dual 48 [(2,p 0x990628f1883162882),(1,p 0x88e628d1483122082),(2,p 0x88e628d1083122082),(3,p 0x1e318a14840e1882),(1,p 0x318c10840a1082)] [])
theorem t52372_ok : checkTreeNode 12 85 10 [1,0,5,0,8,0,2,9,6,4,3] [] [] t52372 = true := by
  decide +kernel
def t52371 : CertTree := (.dual 10003 [(417,p 0x2e5a0e2d0612828f1c83162882),(833,p 0x990838b10830e1882),(833,p 0x890838b10830e1882)] [])
theorem t52371_ok : checkTreeNode 12 85 10 [1,0,5,0,8,9,2,0,6,4,3] [] [] t52371 = true := by
  decide +kernel
def t52370 : CertTree := (.dual 20 [(2,p 0x2e5a0e447314398818c3162882),(1,p 0x890838f1cc50e1882)] [])
theorem t52370_ok : checkTreeNode 12 85 10 [1,0,5,9,8,0,2,0,6,4,3] [] [] t52370 = true := by
  decide +kernel
def t52369 : CertTree := (.conflictDup 0 2 8 10)
theorem t52369_ok : checkTreeNode 12 85 10 [1,9,5,0,8,0,2,0,6,4,3] [] [] t52369 = true := by
  decide +kernel
def t52368 : CertTree := (.dual 48 [(2,p 0x5cb41c990628f1883162882),(1,p 0x5c941c88e628d1483122082),(2,p 0x5c841c88e628d1083122082),(3,p 0x1121071e318a14840e1882),(1,p 0x8420318c10840a1082)] [])
theorem t52368_ok : checkTreeNode 12 85 10 [1,0,5,0,8,0,2,0,6,4,3] [9] [] t52368 = true := by
  decide +kernel
def t52367 : CertTree := (.dual 48 [(2,p 0x1344f1883162882),(1,p 0x113cd1483122082),(2,p 0x113cd1083122082),(3,p 0x3cd14840e1882),(1,p 0x34b10840a1082)] [])
theorem t52367_ok : checkTreeNode 12 85 10 [1,0,5,0,0,0,2,6,9,4,3] [] [] t52367 = true := by
  decide +kernel
def t52366 : CertTree := (.dual 9998 [(128,p 0xb96940b49c5a4c4511c83162882),(769,p 0xb96940b49c524c44f1483122082),(2180,p 0xb10840a1082)] [])
theorem t52366_ok : checkTreeNode 12 85 10 [1,0,5,0,0,9,2,6,0,4,3] [] [] t52366 = true := by
  decide +kernel
def t52365 : CertTree := (.branch false t88286 [(1,t88287),(3,t88288),(5,t88289),(8,t88290)])
theorem t52365_ok : checkTreeNode 12 85 10 [1,0,5,0,9,0,2,6,0,4,3] [] [] t52365 = true := by
  dsimp only [t52365, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t88286_ok,t88287_ok,t88288_ok,t88289_ok,t88290_ok]
  decide +kernel
def t52364 : CertTree := (.branch false t88281 [(1,t88282),(4,t88283),(5,t88284),(8,t88285)])
theorem t52364_ok : checkTreeNode 12 85 10 [1,0,5,9,0,0,2,6,0,4,3] [] [] t52364 = true := by
  dsimp only [t52364, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t88281_ok,t88282_ok,t88283_ok,t88284_ok,t88285_ok]
  decide +kernel
def t52363 : CertTree := (.dual 9998 [(833,p 0xb96940b49c8a258a41842082102),(2500,p 0x25291e5922106),(2500,p 0x294a)] [])
theorem t52363_ok : checkTreeNode 12 85 10 [1,9,5,0,0,0,2,6,0,4,3] [] [] t52363 = true := by
  decide +kernel
def t52362 : CertTree := (.dual 48 [(2,p 0x172d2816939344f1883162882),(1,p 0x172d281293913cd1483122082),(2,p 0xb9694113cd1083122082),(3,p 0x5a523cd14840e1882),(1,p 0x34b10840a1082)] [])
theorem t52362_ok : checkTreeNode 12 85 10 [1,0,5,0,0,0,2,6,0,4,3] [9] [] t52362 = true := by
  decide +kernel
def t52361 : CertTree := (.branch false t88276 [(1,t88277),(3,t88278),(4,t88279),(7,t88280)])
theorem t52361_ok : checkTreeNode 12 85 10 [1,0,5,0,0,6,2,0,9,4,3] [] [] t52361 = true := by
  dsimp only [t52361, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t88276_ok,t88277_ok,t88278_ok,t88279_ok,t88280_ok]
  decide +kernel
def t52360 : CertTree := (.dual 10002 [(244,p 0xb96940b49c5a4c4511c831a3082),(366,p 0xb96940b49c5a4c44f1c83122082),(1341,p 0x525234910830e1882)] [])
theorem t52360_ok : checkTreeNode 12 85 10 [1,0,5,0,0,6,2,9,0,4,3] [] [] t52360 = true := by
  decide +kernel
def t52359 : CertTree := (.dual 10003 [(417,p 0xbae5a0e2d0610828f1c83162882),(1250,p 0x5d1210710830b10830e1882),(416,p 0x2e890838b10830e1882)] [])
theorem t52359_ok : checkTreeNode 12 85 10 [1,0,5,0,9,6,2,0,0,4,3] [] [] t52359 = true := by
  decide +kernel
def t52358 : CertTree := (.branch false t88271 [(1,t88272),(4,t88273),(7,t88274),(8,t88275)])
theorem t52358_ok : checkTreeNode 12 85 10 [1,0,5,9,0,6,2,0,0,4,3] [] [] t52358 = true := by
  dsimp only [t52358, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t88271_ok,t88272_ok,t88273_ok,t88274_ok,t88275_ok]
  decide +kernel
def t52357 : CertTree := (.dual 10000 [(3333,p 0x2e89083884187922106),(3334,p 0x2108)] [])
theorem t52357_ok : checkTreeNode 12 85 10 [1,9,5,0,0,6,2,0,0,4,3] [] [] t52357 = true := by
  decide +kernel
def t52356 : CertTree := (.dual 48 [(2,p 0x175cb41c4a0c44f1883162882),(1,p 0x175c941c420c3cd1483122082),(2,p 0x175c841c420c3cd1083122082),(3,p 0x2e890838d14840e1882),(1,p 0x10840b10840a1082)] [])
theorem t52356_ok : checkTreeNode 12 85 10 [1,0,5,0,0,6,2,0,0,4,3] [9] [] t52356 = true := by
  decide +kernel
def t52355 : CertTree := (.dual 48 [(2,p 0x990628f1883162882),(1,p 0x88e628d1483122082),(2,p 0x88e628d1083122082),(3,p 0x1e318a14840e1882),(1,p 0x318c10840a1082)] [])
theorem t52355_ok : checkTreeNode 12 85 10 [1,0,5,0,6,0,2,9,8,4,3] [] [] t52355 = true := by
  decide +kernel
def t52354 : CertTree := (.conflictDup 4 6 8 11)
theorem t52354_ok : checkTreeNode 12 85 10 [1,0,5,0,6,9,2,0,8,4,3] [] [] t52354 = true := by
  decide +kernel
def t52353 : CertTree := (.conflictDup 3 5 8 11)
theorem t52353_ok : checkTreeNode 12 85 10 [1,0,5,9,6,0,2,0,8,4,3] [] [] t52353 = true := by
  decide +kernel
def t52352 : CertTree := (.conflictDup 0 3 8 11)
theorem t52352_ok : checkTreeNode 12 85 10 [1,9,5,0,6,0,2,0,8,4,3] [] [] t52352 = true := by
  decide +kernel
def t52351 : CertTree := (.dual 48 [(2,p 0x5cb41c990628f1883162882),(1,p 0x5c941c88e628d1483122082),(2,p 0x5c841c88e628d1083122082),(3,p 0x1121071e318a14840e1882),(1,p 0x8420318c10840a1082)] [])
theorem t52351_ok : checkTreeNode 12 85 10 [1,0,5,0,6,0,2,0,8,4,3] [9] [] t52351 = true := by
  decide +kernel
def t52350 : CertTree := (.dual 48 [(2,p 0x990628f1883162882),(1,p 0x88e628d1483122082),(2,p 0x88e628d1083122082),(3,p 0x1e318a14840e1882),(1,p 0x318c10840a1082)] [])
theorem t52350_ok : checkTreeNode 12 85 10 [1,0,5,0,6,0,2,8,9,4,3] [] [] t52350 = true := by
  decide +kernel
def t52349 : CertTree := (.dual 10006 [(541,p 0x5cb4a05a4e2d2616929120831a3082),(270,p 0x172d2812938d14830e1882),(1757,p 0xa1082)] [])
theorem t52349_ok : checkTreeNode 12 85 10 [1,0,5,0,6,9,2,8,0,4,3] [] [] t52349 = true := by
  decide +kernel
def t52348 : CertTree := (.dual 10 [(1,p 0x5cb4a05a4e4c8314398818c3162882)] [])
theorem t52348_ok : checkTreeNode 12 85 10 [1,0,5,9,6,0,2,8,0,4,3] [] [] t52348 = true := by
  decide +kernel
def t52347 : CertTree := (.conflictDup 0 2 6 8)
theorem t52347_ok : checkTreeNode 12 85 10 [1,9,5,0,6,0,2,8,0,4,3] [] [] t52347 = true := by
  decide +kernel
def t52346 : CertTree := (.dual 48 [(2,p 0xb96940b49c990628f1883162882),(1,p 0xb96940949c88e628d1483122082),(2,p 0x5cb4a088e628d1083122082),(3,p 0x2d291e318a14840e1882),(1,p 0x318c10840a1082)] [])
theorem t52346_ok : checkTreeNode 12 85 10 [1,0,5,0,6,0,2,8,0,4,3] [9] [] t52346 = true := by
  decide +kernel
def t52345 : CertTree := (.branch false t88266 [(3,t88267),(5,t88268),(7,t88269),(8,t88270)])
theorem t52345_ok : checkTreeNode 12 85 10 [1,8,5,0,6,0,2,0,0,4,3] [] [] t52345 = true := by
  dsimp only [t52345, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t88266_ok,t88267_ok,t88268_ok,t88269_ok,t88270_ok]
  decide +kernel
def t52344 : CertTree := (.conflictDup 2 4 6 8)
theorem t52344_ok : checkTreeNode 12 85 10 [1,0,5,6,0,0,2,9,8,4,3] [] [] t52344 = true := by
  decide +kernel
def t52343 : CertTree := (.conflictDup 2 4 5 7)
theorem t52343_ok : checkTreeNode 12 85 10 [1,0,5,6,0,9,2,0,8,4,3] [] [] t52343 = true := by
  decide +kernel
def t52342 : CertTree := (.conflictDup 3 5 8 11)
theorem t52342_ok : checkTreeNode 12 85 10 [1,0,5,6,9,0,2,0,8,4,3] [] [] t52342 = true := by
  decide +kernel
def t52341 : CertTree := (.conflictDup 0 3 8 11)
theorem t52341_ok : checkTreeNode 12 85 10 [1,9,5,6,0,0,2,0,8,4,3] [] [] t52341 = true := by
  decide +kernel
def t52340 : CertTree := (.dual 48 [(2,p 0x5cb41c9a2394818a3162882),(1,p 0x5c941c89e314814a3122082),(2,p 0x2e420e44f18a4122082),(3,p 0x22420e3cd14a40e1882),(1,p 0x10840d14a50a1082)] [])
theorem t52340_ok : checkTreeNode 12 85 10 [1,0,5,6,0,0,2,0,8,4,3] [9] [] t52340 = true := by
  decide +kernel
def t52339 : CertTree := (.dual 48 [(2,p 0x9a2394818a3162882),(1,p 0x89e314814a3122082),(2,p 0x44f18a4122082),(3,p 0x3cd14a40e1882),(1,p 0xd14a50a1082)] [])
theorem t52339_ok : checkTreeNode 12 85 10 [1,0,5,6,0,0,2,8,9,4,3] [] [] t52339 = true := by
  decide +kernel
def t52338 : CertTree := (.conflictDup 2 4 5 7)
theorem t52338_ok : checkTreeNode 12 85 10 [1,0,5,6,0,9,2,8,0,4,3] [] [] t52338 = true := by
  decide +kernel
def t52337 : CertTree := (.dual 10 [(1,p 0x5cb4a05a4e4c8314398818c3162882)] [])
theorem t52337_ok : checkTreeNode 12 85 10 [1,0,5,6,9,0,2,8,0,4,3] [] [] t52337 = true := by
  decide +kernel
def t52336 : CertTree := (.conflictDup 0 2 6 8)
theorem t52336_ok : checkTreeNode 12 85 10 [1,9,5,6,0,0,2,8,0,4,3] [] [] t52336 = true := by
  decide +kernel
def t52335 : CertTree := (.dual 48 [(2,p 0xb96940b49c9a2394818a3162882),(1,p 0xb96940949c89e314814a3122082),(2,p 0x2e5a5044f18a4122082),(3,p 0x5a523cd14a40e1882),(1,p 0xd14a50a1082)] [])
theorem t52335_ok : checkTreeNode 12 85 10 [1,0,5,6,0,0,2,8,0,4,3] [9] [] t52335 = true := by
  decide +kernel
def t52334 : CertTree := (.advance 5 7 t88265)
theorem t52334_ok : checkTreeNode 12 85 10 [1,0,5,6,0,8,2,0,9,4,3] [] [] t52334 = true := by
  dsimp only [t52334, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t88265_ok]
  decide +kernel
def t52333 : CertTree := (.conflictDup 2 4 6 8)
theorem t52333_ok : checkTreeNode 12 85 10 [1,0,5,6,0,8,2,9,0,4,3] [] [] t52333 = true := by
  decide +kernel
def t52332 : CertTree := (.dual 48 [(2,p 0x175cb41c4a0c2105162882),(1,p 0xbae4a0e2106122082),(2,p 0xbae420e2106122082),(3,p 0x5d121070e1882),(1,p 0x21080a1082)] [])
theorem t52332_ok : checkTreeNode 12 85 10 [1,0,5,6,9,8,2,0,0,4,3] [] [] t52332 = true := by
  decide +kernel
def t52331 : CertTree := (.conflictDup 0 2 5 7)
theorem t52331_ok : checkTreeNode 12 85 10 [1,9,5,6,0,8,2,0,0,4,3] [] [] t52331 = true := by
  decide +kernel
def t52330 : CertTree := (.dual 48 [(2,p 0xbae5a0e250622394818a3162882),(1,p 0xbae4a0e21061e314814a3122082),(2,p 0x5d7210710830f18a4122082),(3,p 0x2e890838d14a40e1882),(1,p 0x421014a50a1082)] [])
theorem t52330_ok : checkTreeNode 12 85 10 [1,0,5,6,0,8,2,0,0,4,3] [9] [] t52330 = true := by
  decide +kernel
def t52293 : CertTree := (.branch false t88184 [(1,t88185),(3,t88186),(5,t88187),(7,t88188)])
theorem t52293_ok : checkTreeNode 12 85 10 [1,0,7,0,6,0,2,0,4,5,3] [] [] t52293 = true := by
  dsimp only [t52293, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t88184_ok,t88185_ok,t88186_ok,t88187_ok,t88188_ok]
  decide +kernel
def t52292 : CertTree := (.branch false t88179 [(1,t88180),(3,t88181),(5,t88182),(7,t88183)])
theorem t52292_ok : checkTreeNode 12 85 10 [1,0,6,0,7,0,2,0,4,5,3] [] [] t52292 = true := by
  dsimp only [t52292, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t88179_ok,t88180_ok,t88181_ok,t88182_ok,t88183_ok]
  decide +kernel
def t27562 : CertTree := (.conflictDup 6 8 8 10)
theorem t27562_ok : checkTreeNode 12 85 9 [1,0,5,0,0,0,2,8,6,4,3] [] [] t27562 = true := by
  decide +kernel
def t27561 : CertTree := (.conflictDup 5 7 8 10)
theorem t27561_ok : checkTreeNode 12 85 9 [1,0,5,0,0,8,2,0,6,4,3] [] [] t27561 = true := by
  decide +kernel
def t27560 : CertTree := (.branch false t52368 [(1,t52369),(3,t52370),(5,t52371),(7,t52372)])
theorem t27560_ok : checkTreeNode 12 85 9 [1,0,5,0,8,0,2,0,6,4,3] [] [] t27560 = true := by
  dsimp only [t27560, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t52368_ok,t52369_ok,t52370_ok,t52371_ok,t52372_ok]
  decide +kernel
def t27559 : CertTree := (.conflictDup 2 4 8 11)
theorem t27559_ok : checkTreeNode 12 85 9 [1,0,5,8,0,0,2,0,6,4,3] [] [] t27559 = true := by
  decide +kernel
def t27558 : CertTree := (.conflictDup 1 3 8 11)
theorem t27558_ok : checkTreeNode 12 85 9 [1,8,5,0,0,0,2,0,6,4,3] [] [] t27558 = true := by
  decide +kernel
def t27557 : CertTree := (.dual 48 [(2,p 0xb96839344f1883162882),(1,p 0xb9283913cd1483122082),(2,p 0xb9083913cd1083122082),(3,p 0x22420e3cd14840e1882),(1,p 0x421034b10840a1082)] [])
theorem t27557_ok : checkTreeNode 12 85 9 [1,0,5,0,0,0,2,0,6,4,3] [8] [] t27557 = true := by
  decide +kernel
def t27556 : CertTree := (.branch false t52362 [(1,t52363),(3,t52364),(4,t52365),(5,t52366),(8,t52367)])
theorem t27556_ok : checkTreeNode 12 85 9 [1,0,5,0,0,0,2,6,0,4,3] [] [] t27556 = true := by
  dsimp only [t27556, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t52362_ok,t52363_ok,t52364_ok,t52365_ok,t52366_ok,t52367_ok]
  decide +kernel
def t27555 : CertTree := (.branch false t52356 [(1,t52357),(3,t52358),(4,t52359),(7,t52360),(8,t52361)])
theorem t27555_ok : checkTreeNode 12 85 9 [1,0,5,0,0,6,2,0,0,4,3] [] [] t27555 = true := by
  dsimp only [t27555, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t52356_ok,t52357_ok,t52358_ok,t52359_ok,t52360_ok,t52361_ok]
  decide +kernel
def t27554 : CertTree := (.branch false t52351 [(1,t52352),(3,t52353),(5,t52354),(7,t52355)])
theorem t27554_ok : checkTreeNode 12 85 9 [1,0,5,0,6,0,2,0,8,4,3] [] [] t27554 = true := by
  dsimp only [t27554, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t52351_ok,t52352_ok,t52353_ok,t52354_ok,t52355_ok]
  decide +kernel
def t27553 : CertTree := (.branch false t52346 [(1,t52347),(3,t52348),(5,t52349),(8,t52350)])
theorem t27553_ok : checkTreeNode 12 85 9 [1,0,5,0,6,0,2,8,0,4,3] [] [] t27553 = true := by
  dsimp only [t27553, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t52346_ok,t52347_ok,t52348_ok,t52349_ok,t52350_ok]
  decide +kernel
def t27552 : CertTree := (.dual 10000 [(93,p 0xbae5a0e2d0616829120831e3882),(277,p 0xbae5a0e2d0612828f1c83162882),(1111,p 0x5d1210710830b10830e1882),(556,p 0x2e890838b10830e1882)] [])
theorem t27552_ok : checkTreeNode 12 85 9 [1,0,5,0,6,8,2,0,0,4,3] [] [] t27552 = true := by
  decide +kernel
def t27551 : CertTree := (.dual 10000 [(833,p 0xbae5a0e448314398818c3162882),(834,p 0x2e890838f18c50e1882)] [])
theorem t27551_ok : checkTreeNode 12 85 9 [1,0,5,8,6,0,2,0,0,4,3] [] [] t27551 = true := by
  decide +kernel
def t27550 : CertTree := (.advance 0 2 t52345)
theorem t27550_ok : checkTreeNode 12 85 9 [1,8,5,0,6,0,2,0,0,4,3] [] [] t27550 = true := by
  dsimp only [t27550, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t52345_ok]
  decide +kernel
def t27549 : CertTree := (.dual 48 [(2,p 0x175cb41c990628f1883162882),(1,p 0x175c941c88e628d1483122082),(2,p 0x175c841c88e628d1083122082),(3,p 0x5d121071e318a14840e1882),(1,p 0x8420318c10840a1082)] [])
theorem t27549_ok : checkTreeNode 12 85 9 [1,0,5,0,6,0,2,0,0,4,3] [8] [] t27549 = true := by
  decide +kernel
def t27548 : CertTree := (.branch false t52340 [(1,t52341),(4,t52342),(5,t52343),(7,t52344)])
theorem t27548_ok : checkTreeNode 12 85 9 [1,0,5,6,0,0,2,0,8,4,3] [] [] t27548 = true := by
  dsimp only [t27548, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t52340_ok,t52341_ok,t52342_ok,t52343_ok,t52344_ok]
  decide +kernel
def t27547 : CertTree := (.branch false t52335 [(1,t52336),(4,t52337),(5,t52338),(8,t52339)])
theorem t27547_ok : checkTreeNode 12 85 9 [1,0,5,6,0,0,2,8,0,4,3] [] [] t27547 = true := by
  dsimp only [t27547, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t52335_ok,t52336_ok,t52337_ok,t52338_ok,t52339_ok]
  decide +kernel
def t27546 : CertTree := (.branch false t52330 [(1,t52331),(4,t52332),(7,t52333),(8,t52334)])
theorem t27546_ok : checkTreeNode 12 85 9 [1,0,5,6,0,8,2,0,0,4,3] [] [] t27546 = true := by
  dsimp only [t27546, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t52330_ok,t52331_ok,t52332_ok,t52333_ok,t52334_ok]
  decide +kernel
def t27545 : CertTree := (.dual 10000 [(833,p 0xbae5a0e448314398818c3162882),(834,p 0x2e890838f18c50e1882)] [])
theorem t27545_ok : checkTreeNode 12 85 9 [1,0,5,6,8,0,2,0,0,4,3] [] [] t27545 = true := by
  decide +kernel
def t27544 : CertTree := (.dual 10000 [(3333,p 0x1744841c79a2948),(3334,p 0x4210)] [])
theorem t27544_ok : checkTreeNode 12 85 9 [1,8,5,6,0,0,2,0,0,4,3] [] [] t27544 = true := by
  decide +kernel
def t27543 : CertTree := (.dual 48 [(2,p 0x175cb41c9a2394818a3162882),(1,p 0x175c941c89e314814a3122082),(2,p 0xbae420e44f18a4122082),(3,p 0xba2420e3cd14a40e1882),(1,p 0x10840d14a50a1082)] [])
theorem t27543_ok : checkTreeNode 12 85 9 [1,0,5,6,0,0,2,0,0,4,3] [8] [] t27543 = true := by
  decide +kernel
def t27535 : CertTree := (.advance 8 10 t52293)
theorem t27535_ok : checkTreeNode 12 85 9 [1,0,7,0,6,0,2,0,4,5,3] [] [] t27535 = true := by
  dsimp only [t27535, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t52293_ok]
  decide +kernel
def t27534 : CertTree := (.advance 8 10 t52292)
theorem t27534_ok : checkTreeNode 12 85 9 [1,0,6,0,7,0,2,0,4,5,3] [] [] t27534 = true := by
  dsimp only [t27534, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t52292_ok]
  decide +kernel
def t13887 : CertTree := (.branch false t27557 [(1,t27558),(3,t27559),(4,t27560),(5,t27561),(7,t27562)])
theorem t13887_ok : checkTreeNode 12 85 8 [1,0,5,0,0,0,2,0,6,4,3] [] [] t13887 = true := by
  dsimp only [t13887, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t27557_ok,t27558_ok,t27559_ok,t27560_ok,t27561_ok,t27562_ok]
  decide +kernel
def t13886 : CertTree := (.advance 6 8 t27556)
theorem t13886_ok : checkTreeNode 12 85 8 [1,0,5,0,0,0,2,6,0,4,3] [] [] t13886 = true := by
  dsimp only [t13886, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t27556_ok]
  decide +kernel
def t13885 : CertTree := (.advance 5 7 t27555)
theorem t13885_ok : checkTreeNode 12 85 8 [1,0,5,0,0,6,2,0,0,4,3] [] [] t13885 = true := by
  dsimp only [t13885, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t27555_ok]
  decide +kernel
def t13884 : CertTree := (.branch false t27549 [(1,t27550),(3,t27551),(5,t27552),(7,t27553),(8,t27554)])
theorem t13884_ok : checkTreeNode 12 85 8 [1,0,5,0,6,0,2,0,0,4,3] [] [] t13884 = true := by
  dsimp only [t13884, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t27549_ok,t27550_ok,t27551_ok,t27552_ok,t27553_ok,t27554_ok]
  decide +kernel
def t13883 : CertTree := (.branch false t27543 [(1,t27544),(4,t27545),(5,t27546),(7,t27547),(8,t27548)])
theorem t13883_ok : checkTreeNode 12 85 8 [1,0,5,6,0,0,2,0,0,4,3] [] [] t13883 = true := by
  dsimp only [t13883, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t27543_ok,t27544_ok,t27545_ok,t27546_ok,t27547_ok,t27548_ok]
  decide +kernel
def t13881 : CertTree := (.conflictDup 6 8 8 10)
theorem t13881_ok : checkTreeNode 12 85 8 [1,0,0,0,6,0,2,7,4,5,3] [] [] t13881 = true := by
  decide +kernel
def t13880 : CertTree := (.conflictDup 5 7 8 10)
theorem t13880_ok : checkTreeNode 12 85 8 [1,0,0,0,6,7,2,0,4,5,3] [] [] t13880 = true := by
  decide +kernel
def t13879 : CertTree := (.dual 10000 [(278,p 0x5cb41c88e62873106962882),(833,p 0x5cb41c88e62873105922082),(556,p 0x731838a1082),(833,p 0x631838a1082)] [])
theorem t13879_ok : checkTreeNode 12 85 8 [1,0,0,7,6,0,2,0,4,5,3] [] [] t13879 = true := by
  decide +kernel
def t13878 : CertTree := (.advance 9 11 t27535)
theorem t13878_ok : checkTreeNode 12 85 8 [1,0,7,0,6,0,2,0,4,5,3] [] [] t13878 = true := by
  dsimp only [t13878, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t27535_ok]
  decide +kernel
def t13877 : CertTree := (.conflictDup 0 2 9 11)
theorem t13877_ok : checkTreeNode 12 85 8 [1,7,0,0,6,0,2,0,4,5,3] [] [] t13877 = true := by
  decide +kernel
def t13876 : CertTree := (.dual 48 [(2,p 0xb96839320c51e6962882),(1,p 0xb9283911cc51a5922082),(2,p 0xb9083911cc51a4922082),(3,p 0x890838f18c51638e1882),(1,p 0x8420318c10840a1082)] [])
theorem t13876_ok : checkTreeNode 12 85 8 [1,0,0,0,6,0,2,0,4,5,3] [7] [] t13876 = true := by
  decide +kernel
def t13875 : CertTree := (.conflictDup 6 8 8 10)
theorem t13875_ok : checkTreeNode 12 85 8 [1,0,0,6,0,0,2,7,4,5,3] [] [] t13875 = true := by
  decide +kernel
def t13874 : CertTree := (.conflictDup 5 7 8 10)
theorem t13874_ok : checkTreeNode 12 85 8 [1,0,0,6,0,7,2,0,4,5,3] [] [] t13874 = true := by
  decide +kernel
def t13873 : CertTree := (.dual 10 [(1,p 0x5cb41c98e62873105962882),(1,p 0x731838a1082)] [])
theorem t13873_ok : checkTreeNode 12 85 8 [1,0,0,6,7,0,2,0,4,5,3] [] [] t13873 = true := by
  decide +kernel
def t13872 : CertTree := (.dual 9998 [(342,p 0x5cb41c99e39481ca3162882),(548,p 0x5cb41c89e394814a3122082),(411,p 0x4c941c79a294814a3122082),(754,p 0xf14a50a1082)] [])
theorem t13872_ok : checkTreeNode 12 85 8 [1,0,7,6,0,0,2,0,4,5,3] [] [] t13872 = true := by
  decide +kernel
def t13871 : CertTree := (.conflictDup 0 2 9 11)
theorem t13871_ok : checkTreeNode 12 85 8 [1,7,0,6,0,0,2,0,4,5,3] [] [] t13871 = true := by
  decide +kernel
def t13870 : CertTree := (.dual 48 [(2,p 0xb9683934472906962882),(1,p 0xb9283913c62905922082),(2,p 0xb9083913c62904922082),(3,p 0x890838f34529038e1882),(1,p 0x10840d14a50a1082)] [])
theorem t13870_ok : checkTreeNode 12 85 8 [1,0,0,6,0,0,2,0,4,5,3] [7] [] t13870 = true := by
  decide +kernel
def t13869 : CertTree := (.conflictDup 6 8 8 10)
theorem t13869_ok : checkTreeNode 12 85 8 [1,0,6,0,0,0,2,7,4,5,3] [] [] t13869 = true := by
  decide +kernel
def t13868 : CertTree := (.conflictDup 5 7 8 10)
theorem t13868_ok : checkTreeNode 12 85 8 [1,0,6,0,0,7,2,0,4,5,3] [] [] t13868 = true := by
  decide +kernel
def t13867 : CertTree := (.advance 9 11 t27534)
theorem t13867_ok : checkTreeNode 12 85 8 [1,0,6,0,7,0,2,0,4,5,3] [] [] t13867 = true := by
  dsimp only [t13867, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t27534_ok]
  decide +kernel
def t13866 : CertTree := (.dual 9998 [(342,p 0x5cb41c99e39481ca3162882),(548,p 0x5cb41c89e394814a3122082),(411,p 0x4c941c79a294814a3122082),(754,p 0xf14a50a1082)] [])
theorem t13866_ok : checkTreeNode 12 85 8 [1,0,6,7,0,0,2,0,4,5,3] [] [] t13866 = true := by
  decide +kernel
def t13865 : CertTree := (.conflictDup 0 2 9 11)
theorem t13865_ok : checkTreeNode 12 85 8 [1,7,6,0,0,0,2,0,4,5,3] [] [] t13865 = true := by
  decide +kernel
def t13864 : CertTree := (.dual 48 [(2,p 0xb96839344f1883162882),(1,p 0xb9283913cd1483122082),(2,p 0xb9083913cd1083122082),(3,p 0x22420e3cd14840e1882),(1,p 0x421034b10840a1082)] [])
theorem t13864_ok : checkTreeNode 12 85 8 [1,0,6,0,0,0,2,0,4,5,3] [7] [] t13864 = true := by
  decide +kernel
def t6278 : CertTree := (.advance 9 11 t13887)
theorem t6278_ok : checkTreeNode 12 85 7 [1,0,5,0,0,0,2,0,6,4,3] [] [] t6278 = true := by
  dsimp only [t6278, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t13887_ok]
  decide +kernel
def t6277 : CertTree := (.advance 9 11 t13886)
theorem t6277_ok : checkTreeNode 12 85 7 [1,0,5,0,0,0,2,6,0,4,3] [] [] t6277 = true := by
  dsimp only [t6277, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t13886_ok]
  decide +kernel
def t6276 : CertTree := (.advance 9 11 t13885)
theorem t6276_ok : checkTreeNode 12 85 7 [1,0,5,0,0,6,2,0,0,4,3] [] [] t6276 = true := by
  dsimp only [t6276, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t13885_ok]
  decide +kernel
def t6275 : CertTree := (.advance 9 11 t13884)
theorem t6275_ok : checkTreeNode 12 85 7 [1,0,5,0,6,0,2,0,0,4,3] [] [] t6275 = true := by
  dsimp only [t6275, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t13884_ok]
  decide +kernel
def t6274 : CertTree := (.advance 9 11 t13883)
theorem t6274_ok : checkTreeNode 12 85 7 [1,0,5,6,0,0,2,0,0,4,3] [] [] t6274 = true := by
  dsimp only [t6274, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t13883_ok]
  decide +kernel
def t6273 : CertTree := (.conflictDup 0 2 9 11)
theorem t6273_ok : checkTreeNode 12 85 7 [1,6,5,0,0,0,2,0,0,4,3] [] [] t6273 = true := by
  decide +kernel
def t6272 : CertTree := (.dual 48 [(2,p 0x2eb96839344f1883162882),(1,p 0x2eb9283913cd1483122082),(2,p 0x2eb9083913cd1083122082),(3,p 0xba2420e3cd14840e1882),(1,p 0x421034b10840a1082)] [])
theorem t6272_ok : checkTreeNode 12 85 7 [1,0,5,0,0,0,2,0,0,4,3] [6] [] t6272 = true := by
  decide +kernel
def t6270 : CertTree := (.conflictDup 6 8 9 11)
theorem t6270_ok : checkTreeNode 12 85 7 [1,0,0,0,0,0,2,6,4,5,3] [] [] t6270 = true := by
  decide +kernel
def t6269 : CertTree := (.conflictDup 5 7 9 11)
theorem t6269_ok : checkTreeNode 12 85 7 [1,0,0,0,0,6,2,0,4,5,3] [] [] t6269 = true := by
  decide +kernel
def t6268 : CertTree := (.branch false t13876 [(1,t13877),(2,t13878),(3,t13879),(5,t13880),(7,t13881)])
theorem t6268_ok : checkTreeNode 12 85 7 [1,0,0,0,6,0,2,0,4,5,3] [] [] t6268 = true := by
  dsimp only [t6268, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t13876_ok,t13877_ok,t13878_ok,t13879_ok,t13880_ok,t13881_ok]
  decide +kernel
def t6267 : CertTree := (.branch false t13870 [(1,t13871),(2,t13872),(4,t13873),(5,t13874),(7,t13875)])
theorem t6267_ok : checkTreeNode 12 85 7 [1,0,0,6,0,0,2,0,4,5,3] [] [] t6267 = true := by
  dsimp only [t6267, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t13870_ok,t13871_ok,t13872_ok,t13873_ok,t13874_ok,t13875_ok]
  decide +kernel
def t6266 : CertTree := (.branch false t13864 [(1,t13865),(3,t13866),(4,t13867),(5,t13868),(7,t13869)])
theorem t6266_ok : checkTreeNode 12 85 7 [1,0,6,0,0,0,2,0,4,5,3] [] [] t6266 = true := by
  dsimp only [t6266, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t13864_ok,t13865_ok,t13866_ok,t13867_ok,t13868_ok,t13869_ok]
  decide +kernel
def t6265 : CertTree := (.dual 9999 [(588,p 0xb9683913cb24418820c2),(588,p 0xb94838f3cb24318818c2),(589,p 0x21081e59218c6),(3529,p 0x1a59218c6),(1177,p 0x162108)] [])
theorem t6265_ok : checkTreeNode 12 85 7 [1,6,0,0,0,0,2,0,4,5,3] [] [] t6265 = true := by
  decide +kernel
def t6264 : CertTree := (.dual 48 [(2,p 0x172d072689e6962882),(1,p 0x1725072279a5922082),(2,p 0x1721072279a4922082),(3,p 0x1121071e69638e1882),(1,p 0x421034b10840a1082)] [])
theorem t6264_ok : checkTreeNode 12 85 7 [1,0,0,0,0,0,2,0,4,5,3] [6] [] t6264 = true := by
  decide +kernel
def t2327 : CertTree := (.branch false t6272 [(1,t6273),(3,t6274),(4,t6275),(5,t6276),(7,t6277),(8,t6278)])
theorem t2327_ok : checkTreeNode 12 85 6 [1,0,5,0,0,0,2,0,0,4,3] [] [] t2327 = true := by
  dsimp only [t2327, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t6272_ok,t6273_ok,t6274_ok,t6275_ok,t6276_ok,t6277_ok,t6278_ok]
  decide +kernel
def t2325 : CertTree := (.dual 48 [(2,p 0x5d72d072689e6962882),(1,p 0x5d725072279a5922082),(2,p 0x5d721072279a4922082),(3,p 0x5d121071e69638e1882),(1,p 0x421034b10840a1082)] [])
theorem t2325_ok : checkTreeNode 12 85 6 [1,0,0,0,0,0,2,0,0,4,3] [5] [] t2325 = true := by
  decide +kernel
def t2324 : CertTree := (.branch false t6264 [(1,t6265),(2,t6266),(3,t6267),(4,t6268),(5,t6269),(7,t6270)])
theorem t2324_ok : checkTreeNode 12 85 6 [1,0,0,0,0,0,2,0,4,5,3] [] [] t2324 = true := by
  dsimp only [t2324, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t6264_ok,t6265_ok,t6266_ok,t6267_ok,t6268_ok,t6269_ok,t6270_ok]
  decide +kernel
end Pure12L85
