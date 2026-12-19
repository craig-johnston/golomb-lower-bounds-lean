import Pure11L72C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000

namespace Pure11L72
open LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge
open LeapsInBounds.Golomb
def t218295 : CertTree := (.conflictDup 1 4 7 9)
theorem t218295_ok : checkTreeNode 11 72 14 [2,10,6,1,0,8,3,13,4,5] [] [] t218295 = true := by
  decide +kernel
def t218294 : CertTree := (.dual 30 [(1,p 0xa94838a418420a),(2,p 0x54a41c420c),(2,p 0x5210)] [])
theorem t218294_ok : checkTreeNode 11 72 14 [2,10,6,1,13,8,3,0,4,5] [] [] t218294 = true := by
  decide +kernel
def t218293 : CertTree := (.dual 30 [(1,p 0x1529071483111ca40c51852882942),(2,p 0x54a41c420c3c62902946),(2,p 0x29081a2948),(1,p 0x294a)] [])
theorem t218293_ok : checkTreeNode 11 72 14 [2,10,6,1,0,8,3,0,4,5] [13] [] t218293 = true := by
  decide +kernel
def t218292 : CertTree := (.conflictDup 3 7 7 10)
theorem t218292_ok : checkTreeNode 11 72 14 [2,6,0,1,11,7,3,13,4,5] [] [] t218292 = true := by
  decide +kernel
def t218291 : CertTree := (.conflictDup 0 3 4 7)
theorem t218291_ok : checkTreeNode 11 72 14 [2,6,13,1,11,7,3,0,4,5] [] [] t218291 = true := by
  decide +kernel
def t218290 : CertTree := (.dual 30 [(1,p 0xa94838a418420a34518828c2),(2,p 0x54a41c420c2c418820c2),(2,p 0x52101c318818c2)] [])
theorem t218290_ok : checkTreeNode 11 72 14 [2,6,0,1,11,7,3,0,4,5] [13] [] t218290 = true := by
  decide +kernel
def t218289 : CertTree := (.conflictDup 1 3 7 9)
theorem t218289_ok : checkTreeNode 11 72 14 [2,6,11,1,0,7,3,13,4,5] [] [] t218289 = true := by
  decide +kernel
def t218288 : CertTree := (.conflictDup 0 4 4 6)
theorem t218288_ok : checkTreeNode 11 72 14 [2,6,11,1,13,7,3,0,4,5] [] [] t218288 = true := by
  decide +kernel
def t218287 : CertTree := (.dual 30 [(1,p 0x1529071483111ca40c51852882942),(2,p 0x54a41c420c3c62902946),(2,p 0x29081a2948),(1,p 0x294a)] [])
theorem t218287_ok : checkTreeNode 11 72 14 [2,6,11,1,0,7,3,0,4,5] [13] [] t218287 = true := by
  decide +kernel
def t218286 : CertTree := (.conflictDup 3 6 6 10)
theorem t218286_ok : checkTreeNode 11 72 14 [2,4,0,1,9,13,3,8,7,5] [] [] t218286 = true := by
  decide +kernel
def t218285 : CertTree := (.conflictDup 0 4 7 10)
theorem t218285_ok : checkTreeNode 11 72 14 [2,4,13,1,9,0,3,8,7,5] [] [] t218285 = true := by
  decide +kernel
def t218284 : CertTree := (.dual 30 [(1,p 0x548314398834518828c2),(2,p 0x44731431882c418820c2),(2,p 0x1e318a1c318818c2),(1,p 0x318c)] [])
theorem t218284_ok : checkTreeNode 11 72 14 [2,4,0,1,9,0,3,8,7,5] [13] [] t218284 = true := by
  decide +kernel
def t218283 : CertTree := (.conflictDup 4 7 7 9)
theorem t218283_ok : checkTreeNode 11 72 14 [2,4,0,1,9,8,3,13,7,5] [] [] t218283 = true := by
  decide +kernel
def t218282 : CertTree := (.conflictDup 0 4 4 7)
theorem t218282_ok : checkTreeNode 11 72 14 [2,4,13,1,9,8,3,0,7,5] [] [] t218282 = true := by
  decide +kernel
def t218281 : CertTree := (.dual 30 [(1,p 0xa94838a418420a34518828c2),(2,p 0x54a41c420c2c418820c2),(2,p 0x52101c318818c2)] [])
theorem t218281_ok : checkTreeNode 11 72 14 [2,4,0,1,9,8,3,0,7,5] [13] [] t218281 = true := by
  decide +kernel
def t204089 : CertTree := (.conflictDup 5 7 7 9)
theorem t204089_ok : checkTreeNode 11 72 13 [2,8,0,1,6,12,3,11,4,5] [] [] t204089 = true := by
  decide +kernel
def t204088 : CertTree := (.conflictDup 1 3 7 10)
theorem t204088_ok : checkTreeNode 11 72 13 [2,8,12,1,6,0,3,11,4,5] [] [] t204088 = true := by
  decide +kernel
def t204087 : CertTree := (.dual 30 [(1,p 0x548314398834518828c2),(2,p 0x44731431882c418820c2),(2,p 0x1e318a1c318818c2),(1,p 0x318c)] [])
theorem t204087_ok : checkTreeNode 11 72 13 [2,8,0,1,6,0,3,11,4,5] [12] [] t204087 = true := by
  decide +kernel
def t204086 : CertTree := (.conflictDup 3 7 7 10)
theorem t204086_ok : checkTreeNode 11 72 13 [2,8,0,1,6,11,3,12,4,5] [] [] t204086 = true := by
  decide +kernel
def t204085 : CertTree := (.conflictDup 1 3 4 7)
theorem t204085_ok : checkTreeNode 11 72 13 [2,8,12,1,6,11,3,0,4,5] [] [] t204085 = true := by
  decide +kernel
def t204084 : CertTree := (.dual 30 [(1,p 0xa94838a418420a34518828c2),(2,p 0x54a41c420c2c418820c2),(2,p 0x52101c318818c2)] [])
theorem t204084_ok : checkTreeNode 11 72 13 [2,8,0,1,6,11,3,0,4,5] [12] [] t204084 = true := by
  decide +kernel
def t204083 : CertTree := (.branch false t218293 [(4,t218294),(7,t218295)])
theorem t204083_ok : checkTreeNode 11 72 13 [2,10,6,1,0,8,3,0,4,5] [] [] t204083 = true := by
  dsimp only [t204083, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t218293_ok,t218294_ok,t218295_ok]
  decide +kernel
def t204082 : CertTree := (.branch false t218290 [(2,t218291),(7,t218292)])
theorem t204082_ok : checkTreeNode 11 72 13 [2,6,0,1,11,7,3,0,4,5] [] [] t204082 = true := by
  dsimp only [t204082, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t218290_ok,t218291_ok,t218292_ok]
  decide +kernel
def t204081 : CertTree := (.branch false t218287 [(4,t218288),(7,t218289)])
theorem t204081_ok : checkTreeNode 11 72 13 [2,6,11,1,0,7,3,0,4,5] [] [] t204081 = true := by
  dsimp only [t204081, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t218287_ok,t218288_ok,t218289_ok]
  decide +kernel
def t204080 : CertTree := (.conflictDup 3 6 7 10)
theorem t204080_ok : checkTreeNode 11 72 13 [2,5,0,1,8,12,3,11,4,6] [] [] t204080 = true := by
  decide +kernel
def t204079 : CertTree := (.conflictDup 2 5 7 10)
theorem t204079_ok : checkTreeNode 11 72 13 [2,5,12,1,8,0,3,11,4,6] [] [] t204079 = true := by
  decide +kernel
def t204078 : CertTree := (.dual 30 [(1,p 0x548314398834518828c2),(2,p 0x44731431882c418820c2),(2,p 0x1e318a1c318818c2),(1,p 0x318c)] [])
theorem t204078_ok : checkTreeNode 11 72 13 [2,5,0,1,8,0,3,11,4,6] [12] [] t204078 = true := by
  decide +kernel
def t204077 : CertTree := (.conflictDup 4 7 7 10)
theorem t204077_ok : checkTreeNode 11 72 13 [2,5,0,1,8,11,3,12,4,6] [] [] t204077 = true := by
  decide +kernel
def t204076 : CertTree := (.conflictDup 0 3 4 6)
theorem t204076_ok : checkTreeNode 11 72 13 [2,5,12,1,8,11,3,0,4,6] [] [] t204076 = true := by
  decide +kernel
def t204075 : CertTree := (.dual 30 [(1,p 0xa94838a418420a34518828c2),(2,p 0x54a41c420c2c418820c2),(2,p 0x52101c318818c2)] [])
theorem t204075_ok : checkTreeNode 11 72 13 [2,5,0,1,8,11,3,0,4,6] [12] [] t204075 = true := by
  decide +kernel
def t204074 : CertTree := (.dual 30 [(1,p 0x34518828c2),(2,p 0x2c418820c2),(2,p 0x1c318818c2)] [])
theorem t204074_ok : checkTreeNode 11 72 13 [2,6,0,1,10,12,3,4,9,5] [] [] t204074 = true := by
  decide +kernel
def t204073 : CertTree := (.conflictDup 1 3 7 10)
theorem t204073_ok : checkTreeNode 11 72 13 [2,6,12,1,10,0,3,4,9,5] [] [] t204073 = true := by
  decide +kernel
def t204072 : CertTree := (.dual 30 [(1,p 0x548314398834518828c2),(2,p 0x44731431882c418820c2),(2,p 0x1e318a1c318818c2),(1,p 0x318c)] [])
theorem t204072_ok : checkTreeNode 11 72 13 [2,6,0,1,10,0,3,4,9,5] [12] [] t204072 = true := by
  decide +kernel
def t204071 : CertTree := (.branch false t218284 [(2,t218285),(5,t218286)])
theorem t204071_ok : checkTreeNode 11 72 13 [2,4,0,1,9,0,3,8,7,5] [] [] t204071 = true := by
  dsimp only [t204071, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t218284_ok,t218285_ok,t218286_ok]
  decide +kernel
def t204070 : CertTree := (.branch false t218281 [(2,t218282),(7,t218283)])
theorem t204070_ok : checkTreeNode 11 72 13 [2,4,0,1,9,8,3,0,7,5] [] [] t204070 = true := by
  dsimp only [t204070, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t218281_ok,t218282_ok,t218283_ok]
  decide +kernel
def t178463 : CertTree := (.branch false t204087 [(2,t204088),(5,t204089)])
theorem t178463_ok : checkTreeNode 11 72 12 [2,8,0,1,6,0,3,11,4,5] [] [] t178463 = true := by
  dsimp only [t178463, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t204087_ok,t204088_ok,t204089_ok]
  decide +kernel
def t178462 : CertTree := (.branch false t204084 [(2,t204085),(7,t204086)])
theorem t178462_ok : checkTreeNode 11 72 12 [2,8,0,1,6,11,3,0,4,5] [] [] t178462 = true := by
  dsimp only [t178462, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t204084_ok,t204085_ok,t204086_ok]
  decide +kernel
def t178461 : CertTree := (.dual 7 [(1,p 0x2a520e4473143988)] [])
theorem t178461_ok : checkTreeNode 11 72 12 [2,8,11,1,6,0,3,0,4,5] [] [] t178461 = true := by
  decide +kernel
def t178460 : CertTree := (.dual 10003 [(1429,p 0x2a520e3c731439882c418820c2),(1428,p 0x8420318c)] [])
theorem t178460_ok : checkTreeNode 11 72 12 [2,8,0,1,6,0,3,0,4,5] [11] [] t178460 = true := by
  decide +kernel
def t178459 : CertTree := (.advance 0 2 t204083)
theorem t178459_ok : checkTreeNode 11 72 12 [2,10,6,1,0,8,3,0,4,5] [] [] t178459 = true := by
  dsimp only [t178459, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t204083_ok]
  decide +kernel
def t178458 : CertTree := (.dual 6 [(1,p 0x1e394824418820c2)] [])
theorem t178458_ok : checkTreeNode 11 72 12 [2,6,0,1,0,7,3,11,4,5] [] [] t178458 = true := by
  decide +kernel
def t178457 : CertTree := (.advance 3 5 t204082)
theorem t178457_ok : checkTreeNode 11 72 12 [2,6,0,1,11,7,3,0,4,5] [] [] t178457 = true := by
  dsimp only [t178457, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t204082_ok]
  decide +kernel
def t178456 : CertTree := (.advance 2 4 t204081)
theorem t178456_ok : checkTreeNode 11 72 12 [2,6,11,1,0,7,3,0,4,5] [] [] t178456 = true := by
  dsimp only [t178456, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t204081_ok]
  decide +kernel
def t178455 : CertTree := (.dual 9 [(1,p 0x2a520e29061e394834418820c2)] [])
theorem t178455_ok : checkTreeNode 11 72 12 [2,6,0,1,0,7,3,0,4,5] [11] [] t178455 = true := by
  decide +kernel
def t178454 : CertTree := (.branch false t204078 [(2,t204079),(5,t204080)])
theorem t178454_ok : checkTreeNode 11 72 12 [2,5,0,1,8,0,3,11,4,6] [] [] t178454 = true := by
  dsimp only [t178454, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t204078_ok,t204079_ok,t204080_ok]
  decide +kernel
def t178453 : CertTree := (.branch false t204075 [(2,t204076),(7,t204077)])
theorem t178453_ok : checkTreeNode 11 72 12 [2,5,0,1,8,11,3,0,4,6] [] [] t178453 = true := by
  dsimp only [t178453, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t204075_ok,t204076_ok,t204077_ok]
  decide +kernel
def t178452 : CertTree := (.dual 7 [(1,p 0x2a520e4473143988)] [])
theorem t178452_ok : checkTreeNode 11 72 12 [2,5,11,1,8,0,3,0,4,6] [] [] t178452 = true := by
  decide +kernel
def t178451 : CertTree := (.dual 10003 [(1429,p 0x2a520e3c731439882c418820c2),(1428,p 0x8420318c)] [])
theorem t178451_ok : checkTreeNode 11 72 12 [2,5,0,1,8,0,3,0,4,6] [11] [] t178451 = true := by
  decide +kernel
def t178450 : CertTree := (.branch false t204072 [(2,t204073),(5,t204074)])
theorem t178450_ok : checkTreeNode 11 72 12 [2,6,0,1,10,0,3,4,9,5] [] [] t178450 = true := by
  dsimp only [t178450, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t204072_ok,t204073_ok,t204074_ok]
  decide +kernel
def t178449 : CertTree := (.advance 8 10 t204071)
theorem t178449_ok : checkTreeNode 11 72 12 [2,4,0,1,9,0,3,8,7,5] [] [] t178449 = true := by
  dsimp only [t178449, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t204071_ok]
  decide +kernel
def t178448 : CertTree := (.advance 8 10 t204070)
theorem t178448_ok : checkTreeNode 11 72 12 [2,4,0,1,9,8,3,0,7,5] [] [] t178448 = true := by
  dsimp only [t178448, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t204070_ok]
  decide +kernel
def t178447 : CertTree := (.conflictDup 4 7 7 10)
theorem t178447_ok : checkTreeNode 11 72 12 [2,4,0,1,8,11,3,10,7,5] [] [] t178447 = true := by
  decide +kernel
def t178446 : CertTree := (.conflictDup 2 4 8 10)
theorem t178446_ok : checkTreeNode 11 72 12 [2,4,11,1,8,0,3,10,7,5] [] [] t178446 = true := by
  decide +kernel
def t178445 : CertTree := (.dual 30 [(1,p 0x548314398834518828c2),(2,p 0x44731431882c418820c2),(2,p 0x1e318a1c318818c2),(1,p 0x318c)] [])
theorem t178445_ok : checkTreeNode 11 72 12 [2,4,0,1,8,0,3,10,7,5] [11] [] t178445 = true := by
  decide +kernel
def t178444 : CertTree := (.conflictDup 4 6 7 9)
theorem t178444_ok : checkTreeNode 11 72 12 [2,4,0,1,8,10,3,11,7,5] [] [] t178444 = true := by
  decide +kernel
def t178443 : CertTree := (.conflictDup 2 4 8 10)
theorem t178443_ok : checkTreeNode 11 72 12 [2,4,11,1,8,10,3,0,7,5] [] [] t178443 = true := by
  decide +kernel
def t178442 : CertTree := (.dual 30 [(1,p 0xa94838a418420a34518828c2),(2,p 0x54a41c420c2c418820c2),(2,p 0x52101c318818c2)] [])
theorem t178442_ok : checkTreeNode 11 72 12 [2,4,0,1,8,10,3,0,7,5] [11] [] t178442 = true := by
  decide +kernel
def t144584 : CertTree := (.conflictDup 3 6 7 10)
theorem t144584_ok : checkTreeNode 11 72 11 [2,0,0,1,6,10,3,8,4,5] [] [] t144584 = true := by
  decide +kernel
def t144583 : CertTree := (.conflictDup 2 5 7 10)
theorem t144583_ok : checkTreeNode 11 72 11 [2,0,10,1,6,0,3,8,4,5] [] [] t144583 = true := by
  decide +kernel
def t144582 : CertTree := (.conflictDup 0 2 7 9)
theorem t144582_ok : checkTreeNode 11 72 11 [2,10,0,1,6,0,3,8,4,5] [] [] t144582 = true := by
  decide +kernel
def t144581 : CertTree := (.dual 30 [(1,p 0xa9062873106962882),(2,p 0x88e62863105922082),(2,p 0x3c631438e1882),(1,p 0x18c60a1082)] [])
theorem t144581_ok : checkTreeNode 11 72 11 [2,0,0,1,6,0,3,8,4,5] [10] [] t144581 = true := by
  decide +kernel
def t144580 : CertTree := (.branch false t178460 [(2,t178461),(5,t178462),(7,t178463)])
theorem t144580_ok : checkTreeNode 11 72 11 [2,8,0,1,6,0,3,0,4,5] [] [] t144580 = true := by
  dsimp only [t144580, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t178460_ok,t178461_ok,t178462_ok,t178463_ok]
  decide +kernel
def t144579 : CertTree := (.dual 10002 [(833,p 0x1e314818a3122082),(834,p 0x1e294814a3122082)] [])
theorem t144579_ok : checkTreeNode 11 72 11 [2,0,6,1,0,8,3,10,4,5] [] [] t144579 = true := by
  decide +kernel
def t144578 : CertTree := (.conflictDup 3 5 5 7)
theorem t144578_ok : checkTreeNode 11 72 11 [2,0,6,1,10,8,3,0,4,5] [] [] t144578 = true := by
  decide +kernel
def t144577 : CertTree := (.advance 5 7 t178459)
theorem t144577_ok : checkTreeNode 11 72 11 [2,10,6,1,0,8,3,0,4,5] [] [] t144577 = true := by
  dsimp only [t144577, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t178459_ok]
  decide +kernel
def t144576 : CertTree := (.dual 30 [(1,p 0x2a520e290622394818a3162882),(2,p 0x2a520e21061e314814a3122082),(2,p 0x14840d14a40e1882),(1,p 0x14a50a1082)] [])
theorem t144576_ok : checkTreeNode 11 72 11 [2,0,6,1,0,8,3,0,4,5] [10] [] t144576 = true := by
  decide +kernel
def t144575 : CertTree := (.branch false t178455 [(2,t178456),(4,t178457),(7,t178458)])
theorem t144575_ok : checkTreeNode 11 72 11 [2,6,0,1,0,7,3,0,4,5] [] [] t144575 = true := by
  dsimp only [t144575, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t178455_ok,t178456_ok,t178457_ok,t178458_ok]
  decide +kernel
def t144574 : CertTree := (.branch false t178451 [(2,t178452),(5,t178453),(7,t178454)])
theorem t144574_ok : checkTreeNode 11 72 11 [2,5,0,1,8,0,3,0,4,6] [] [] t144574 = true := by
  dsimp only [t144574, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t178451_ok,t178452_ok,t178453_ok,t178454_ok]
  decide +kernel
def t144573 : CertTree := (.conflictDup 5 7 7 9)
theorem t144573_ok : checkTreeNode 11 72 11 [2,6,0,1,0,10,3,4,9,5] [] [] t144573 = true := by
  decide +kernel
def t144572 : CertTree := (.advance 3 5 t178450)
theorem t144572_ok : checkTreeNode 11 72 11 [2,6,0,1,10,0,3,4,9,5] [] [] t144572 = true := by
  dsimp only [t144572, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t178450_ok]
  decide +kernel
def t144571 : CertTree := (.conflictDup 0 3 7 10)
theorem t144571_ok : checkTreeNode 11 72 11 [2,6,10,1,0,0,3,4,9,5] [] [] t144571 = true := by
  decide +kernel
def t144570 : CertTree := (.dual 30 [(1,p 0xaa2394834518828c2),(2,p 0x89e31482c418820c2),(2,p 0x79a29481c318818c2),(1,p 0x1a294a)] [])
theorem t144570_ok : checkTreeNode 11 72 11 [2,6,0,1,0,0,3,4,9,5] [10] [] t144570 = true := by
  decide +kernel
def t144569 : CertTree := (.advance 6 8 t178449)
theorem t144569_ok : checkTreeNode 11 72 11 [2,4,0,1,9,0,3,8,7,5] [] [] t144569 = true := by
  dsimp only [t144569, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t178449_ok]
  decide +kernel
def t144568 : CertTree := (.advance 5 7 t178448)
theorem t144568_ok : checkTreeNode 11 72 11 [2,4,0,1,9,8,3,0,7,5] [] [] t144568 = true := by
  dsimp only [t144568, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t178448_ok]
  decide +kernel
def t144567 : CertTree := (.branch false t178445 [(2,t178446),(5,t178447)])
theorem t144567_ok : checkTreeNode 11 72 11 [2,4,0,1,8,0,3,10,7,5] [] [] t144567 = true := by
  dsimp only [t144567, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t178445_ok,t178446_ok,t178447_ok]
  decide +kernel
def t144566 : CertTree := (.branch false t178442 [(2,t178443),(7,t178444)])
theorem t144566_ok : checkTreeNode 11 72 11 [2,4,0,1,8,10,3,0,7,5] [] [] t144566 = true := by
  dsimp only [t144566, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t178442_ok,t178443_ok,t178444_ok]
  decide +kernel
def t144565 : CertTree := (.dual 6 [(1,p 0x54a41c78e62863103186)] [])
theorem t144565_ok : checkTreeNode 11 72 11 [2,4,10,1,8,0,3,0,7,5] [] [] t144565 = true := by
  decide +kernel
def t144564 : CertTree := (.dual 8 [(1,p 0x2a520e3c731431882c518820c2),(2,p 0x8420318c)] [])
theorem t144564_ok : checkTreeNode 11 72 11 [2,4,0,1,8,0,3,0,7,5] [10] [] t144564 = true := by
  decide +kernel
def t105340 : CertTree := (.branch false t144581 [(1,t144582),(2,t144583),(5,t144584)])
theorem t105340_ok : checkTreeNode 11 72 10 [2,0,0,1,6,0,3,8,4,5] [] [] t105340 = true := by
  dsimp only [t105340, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t144581_ok,t144582_ok,t144583_ok,t144584_ok]
  decide +kernel
def t105339 : CertTree := (.advance 0 2 t144580)
theorem t105339_ok : checkTreeNode 11 72 10 [2,8,0,1,6,0,3,0,4,5] [] [] t105339 = true := by
  dsimp only [t105339, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t144580_ok]
  decide +kernel
def t105338 : CertTree := (.branch false t144576 [(1,t144577),(4,t144578),(7,t144579)])
theorem t105338_ok : checkTreeNode 11 72 10 [2,0,6,1,0,8,3,0,4,5] [] [] t105338 = true := by
  dsimp only [t105338, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t144576_ok,t144577_ok,t144578_ok,t144579_ok]
  decide +kernel
def t105337 : CertTree := (.advance 5 7 t144575)
theorem t105337_ok : checkTreeNode 11 72 10 [2,6,0,1,0,7,3,0,4,5] [] [] t105337 = true := by
  dsimp only [t105337, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t144575_ok]
  decide +kernel
def t105336 : CertTree := (.conflictDup 5 7 7 9)
theorem t105336_ok : checkTreeNode 11 72 10 [2,5,0,1,0,9,3,8,4,6] [] [] t105336 = true := by
  decide +kernel
def t105335 : CertTree := (.conflictDup 3 5 8 10)
theorem t105335_ok : checkTreeNode 11 72 10 [2,5,0,1,9,0,3,8,4,6] [] [] t105335 = true := by
  decide +kernel
def t105334 : CertTree := (.conflictDup 2 4 8 10)
theorem t105334_ok : checkTreeNode 11 72 10 [2,5,9,1,0,0,3,8,4,6] [] [] t105334 = true := by
  decide +kernel
def t105333 : CertTree := (.dual 30 [(1,p 0xaa2394834518828c2),(2,p 0x89e31482c418820c2),(2,p 0x79a29481c318818c2),(1,p 0x1a294a)] [])
theorem t105333_ok : checkTreeNode 11 72 10 [2,5,0,1,0,0,3,8,4,6] [9] [] t105333 = true := by
  decide +kernel
def t105332 : CertTree := (.dual 5 [(1,p 0x1e314824418818c2)] [])
theorem t105332_ok : checkTreeNode 11 72 10 [2,5,0,1,0,8,3,9,4,6] [] [] t105332 = true := by
  decide +kernel
def t105331 : CertTree := (.conflictDup 3 5 8 10)
theorem t105331_ok : checkTreeNode 11 72 10 [2,5,0,1,9,8,3,0,4,6] [] [] t105331 = true := by
  decide +kernel
def t105330 : CertTree := (.conflictDup 2 4 8 10)
theorem t105330_ok : checkTreeNode 11 72 10 [2,5,9,1,0,8,3,0,4,6] [] [] t105330 = true := by
  decide +kernel
def t105329 : CertTree := (.dual 30 [(1,p 0x2a520e290622394834518828c2),(2,p 0x2a520e21061e31482c418820c2),(2,p 0x29081a29481c318818c2),(1,p 0x294a)] [])
theorem t105329_ok : checkTreeNode 11 72 10 [2,5,0,1,0,8,3,0,4,6] [9] [] t105329 = true := by
  decide +kernel
def t105328 : CertTree := (.advance 8 10 t144574)
theorem t105328_ok : checkTreeNode 11 72 10 [2,5,0,1,8,0,3,0,4,6] [] [] t105328 = true := by
  dsimp only [t105328, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t144574_ok]
  decide +kernel
def t105327 : CertTree := (.branch false t144570 [(2,t144571),(4,t144572),(5,t144573)])
theorem t105327_ok : checkTreeNode 11 72 10 [2,6,0,1,0,0,3,4,9,5] [] [] t105327 = true := by
  dsimp only [t105327, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t144570_ok,t144571_ok,t144572_ok,t144573_ok]
  decide +kernel
def t105326 : CertTree := (.dual 10000 [(833,p 0x54a4a0524e29262241482c518820c2),(556,p 0x2a525029271a294824418820c2)] [])
theorem t105326_ok : checkTreeNode 11 72 10 [2,6,0,1,0,9,3,4,0,5] [] [] t105326 = true := by
  decide +kernel
def t105325 : CertTree := (.dual 17 [(1,p 0x54a4a0524e44831441882c518828c2),(1,p 0x54a4a0524e44831439882c518820c2)] [])
theorem t105325_ok : checkTreeNode 11 72 10 [2,6,0,1,9,0,3,4,0,5] [] [] t105325 = true := by
  decide +kernel
def t105324 : CertTree := (.dual 10002 [(833,p 0x2a525029272288c520528c2944),(834,p 0xa94940a49c89e2948)] [])
theorem t105324_ok : checkTreeNode 11 72 10 [2,6,9,1,0,0,3,4,0,5] [] [] t105324 = true := by
  decide +kernel
def t105323 : CertTree := (.dual 30 [(1,p 0xa94940a49caa2394834518828c2),(2,p 0xa94940a49c89e31482c418820c2),(2,p 0x54a4a079a29481c318818c2),(1,p 0x29291a294a)] [])
theorem t105323_ok : checkTreeNode 11 72 10 [2,6,0,1,0,0,3,4,0,5] [9] [] t105323 = true := by
  decide +kernel
def t105322 : CertTree := (.conflictDup 5 7 8 10)
theorem t105322_ok : checkTreeNode 11 72 10 [2,4,0,1,0,9,3,8,7,5] [] [] t105322 = true := by
  decide +kernel
def t105321 : CertTree := (.advance 3 5 t144569)
theorem t105321_ok : checkTreeNode 11 72 10 [2,4,0,1,9,0,3,8,7,5] [] [] t105321 = true := by
  dsimp only [t105321, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t144569_ok]
  decide +kernel
def t105320 : CertTree := (.conflictDup 0 3 7 9)
theorem t105320_ok : checkTreeNode 11 72 10 [2,4,9,1,0,0,3,8,7,5] [] [] t105320 = true := by
  decide +kernel
def t105319 : CertTree := (.dual 30 [(1,p 0xaa2394834518828c2),(2,p 0x89e31482c418820c2),(2,p 0x79a29481c318818c2),(1,p 0x1a294a)] [])
theorem t105319_ok : checkTreeNode 11 72 10 [2,4,0,1,0,0,3,8,7,5] [9] [] t105319 = true := by
  decide +kernel
def t105318 : CertTree := (.conflictDup 6 8 8 10)
theorem t105318_ok : checkTreeNode 11 72 10 [2,4,0,1,0,8,3,9,7,5] [] [] t105318 = true := by
  decide +kernel
def t105317 : CertTree := (.advance 3 5 t144568)
theorem t105317_ok : checkTreeNode 11 72 10 [2,4,0,1,9,8,3,0,7,5] [] [] t105317 = true := by
  dsimp only [t105317, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t144568_ok]
  decide +kernel
def t105316 : CertTree := (.dual 4 [(1,p 0x22420e2c52902946),(1,p 0x44841c294a)] [])
theorem t105316_ok : checkTreeNode 11 72 10 [2,4,9,1,0,8,3,0,7,5] [] [] t105316 = true := by
  decide +kernel
def t105315 : CertTree := (.dual 10002 [(196,p 0x2a520e29062641483c718838c2),(588,p 0x2a520e25061e394824418820c2),(589,p 0x264a0e21061e314824418820c2)] [])
theorem t105315_ok : checkTreeNode 11 72 10 [2,4,0,1,0,8,3,0,7,5] [9] [] t105315 = true := by
  decide +kernel
def t105314 : CertTree := (.branch false t144564 [(2,t144565),(5,t144566),(7,t144567)])
theorem t105314_ok : checkTreeNode 11 72 10 [2,4,0,1,8,0,3,0,7,5] [] [] t105314 = true := by
  dsimp only [t105314, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t144564_ok,t144565_ok,t144566_ok,t144567_ok]
  decide +kernel
def t105313 : CertTree := (.dual 6 [(1,p 0x1e394824418820c2)] [])
theorem t105313_ok : checkTreeNode 11 72 10 [2,4,0,1,0,9,3,7,8,5] [] [] t105313 = true := by
  decide +kernel
def t105312 : CertTree := (.conflictDup 3 5 6 8)
theorem t105312_ok : checkTreeNode 11 72 10 [2,4,0,1,9,0,3,7,8,5] [] [] t105312 = true := by
  decide +kernel
def t105311 : CertTree := (.conflictDup 1 3 8 10)
theorem t105311_ok : checkTreeNode 11 72 10 [2,4,9,1,0,0,3,7,8,5] [] [] t105311 = true := by
  decide +kernel
def t105310 : CertTree := (.dual 30 [(1,p 0xaa2394834518828c2),(2,p 0x89e31482c418820c2),(2,p 0x79a29481c318818c2),(1,p 0x1a294a)] [])
theorem t105310_ok : checkTreeNode 11 72 10 [2,4,0,1,0,0,3,7,8,5] [9] [] t105310 = true := by
  decide +kernel
def t105309 : CertTree := (.dual 6 [(1,p 0x1e394824418820c2)] [])
theorem t105309_ok : checkTreeNode 11 72 10 [2,4,0,1,0,7,3,9,8,5] [] [] t105309 = true := by
  decide +kernel
def t105308 : CertTree := (.conflictDup 3 5 5 7)
theorem t105308_ok : checkTreeNode 11 72 10 [2,4,0,1,9,7,3,0,8,5] [] [] t105308 = true := by
  decide +kernel
def t105307 : CertTree := (.conflictDup 1 3 8 10)
theorem t105307_ok : checkTreeNode 11 72 10 [2,4,9,1,0,7,3,0,8,5] [] [] t105307 = true := by
  decide +kernel
def t105306 : CertTree := (.dual 30 [(1,p 0x2a520e290622394834518828c2),(2,p 0x2a520e21061e31482c418820c2),(2,p 0x29081a29481c318818c2),(1,p 0x294a)] [])
theorem t105306_ok : checkTreeNode 11 72 10 [2,4,0,1,0,7,3,0,8,5] [9] [] t105306 = true := by
  decide +kernel
def t66283 : CertTree := (.advance 8 10 t105340)
theorem t66283_ok : checkTreeNode 11 72 9 [2,0,0,1,6,0,3,8,4,5] [] [] t66283 = true := by
  dsimp only [t66283, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t105340_ok]
  decide +kernel
def t66282 : CertTree := (.dual 10 [(1,p 0x1529071483084146962882),(1,p 0xa1082)] [])
theorem t66282_ok : checkTreeNode 11 72 9 [2,0,0,1,6,8,3,0,4,5] [] [] t66282 = true := by
  decide +kernel
def t66281 : CertTree := (.conflictDup 2 4 8 10)
theorem t66281_ok : checkTreeNode 11 72 9 [2,0,8,1,6,0,3,0,4,5] [] [] t66281 = true := by
  decide +kernel
def t66280 : CertTree := (.advance 8 10 t105339)
theorem t66280_ok : checkTreeNode 11 72 9 [2,8,0,1,6,0,3,0,4,5] [] [] t66280 = true := by
  dsimp only [t66280, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t105339_ok]
  decide +kernel
def t66279 : CertTree := (.dual 30 [(1,p 0x54a41ca9062873106962882),(2,p 0x54a41c88e62863105922082),(2,p 0x52103c631438e1882),(1,p 0x18c60a1082)] [])
theorem t66279_ok : checkTreeNode 11 72 9 [2,0,0,1,6,0,3,0,4,5] [8] [] t66279 = true := by
  decide +kernel
def t66278 : CertTree := (.dual 10002 [(1111,p 0x89e314818a3122082),(556,p 0x89a294814a3122082)] [])
theorem t66278_ok : checkTreeNode 11 72 9 [2,0,6,1,0,0,3,8,4,5] [] [] t66278 = true := by
  decide +kernel
def t66277 : CertTree := (.advance 8 10 t105338)
theorem t66277_ok : checkTreeNode 11 72 9 [2,0,6,1,0,8,3,0,4,5] [] [] t66277 = true := by
  dsimp only [t66277, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t105338_ok]
  decide +kernel
def t66276 : CertTree := (.conflictDup 3 5 8 10)
theorem t66276_ok : checkTreeNode 11 72 9 [2,0,6,1,8,0,3,0,4,5] [] [] t66276 = true := by
  decide +kernel
def t66275 : CertTree := (.dual 10001 [(1667,p 0x4c941c7962948),(3333,p 0x84207962948)] [])
theorem t66275_ok : checkTreeNode 11 72 9 [2,8,6,1,0,0,3,0,4,5] [] [] t66275 = true := by
  decide +kernel
def t66274 : CertTree := (.dual 30 [(1,p 0x54a41caa2394818a3162882),(2,p 0x54a41c89e314814a3122082),(2,p 0x52103cd14a40e1882),(1,p 0xd14a50a1082)] [])
theorem t66274_ok : checkTreeNode 11 72 9 [2,0,6,1,0,0,3,0,4,5] [8] [] t66274 = true := by
  decide +kernel
def t66273 : CertTree := (.advance 8 10 t105337)
theorem t66273_ok : checkTreeNode 11 72 9 [2,6,0,1,0,7,3,0,4,5] [] [] t66273 = true := by
  dsimp only [t66273, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t105337_ok]
  decide +kernel
def t66272 : CertTree := (.branch false t105333 [(2,t105334),(4,t105335),(5,t105336)])
theorem t66272_ok : checkTreeNode 11 72 9 [2,5,0,1,0,0,3,8,4,6] [] [] t66272 = true := by
  dsimp only [t66272, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t105333_ok,t105334_ok,t105335_ok,t105336_ok]
  decide +kernel
def t66271 : CertTree := (.branch false t105329 [(2,t105330),(4,t105331),(7,t105332)])
theorem t66271_ok : checkTreeNode 11 72 9 [2,5,0,1,0,8,3,0,4,6] [] [] t66271 = true := by
  dsimp only [t66271, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t105329_ok,t105330_ok,t105331_ok,t105332_ok]
  decide +kernel
def t66270 : CertTree := (.advance 3 5 t105328)
theorem t66270_ok : checkTreeNode 11 72 9 [2,5,0,1,8,0,3,0,4,6] [] [] t66270 = true := by
  dsimp only [t66270, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t105328_ok]
  decide +kernel
def t66269 : CertTree := (.dual 8 [(1,p 0xa9483913c62902946),(1,p 0x84207962948)] [])
theorem t66269_ok : checkTreeNode 11 72 9 [2,5,8,1,0,0,3,0,4,6] [] [] t66269 = true := by
  decide +kernel
def t66268 : CertTree := (.dual 30 [(1,p 0x54a41caa2394834518828c2),(2,p 0x54a41c89e31482c418820c2),(2,p 0xa42079a29481c318818c2),(1,p 0x1a294a)] [])
theorem t66268_ok : checkTreeNode 11 72 9 [2,5,0,1,0,0,3,0,4,6] [8] [] t66268 = true := by
  decide +kernel
def t66267 : CertTree := (.branch false t105323 [(2,t105324),(4,t105325),(5,t105326),(8,t105327)])
theorem t66267_ok : checkTreeNode 11 72 9 [2,6,0,1,0,0,3,4,0,5] [] [] t66267 = true := by
  dsimp only [t66267, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t105323_ok,t105324_ok,t105325_ok,t105326_ok,t105327_ok]
  decide +kernel
def t66266 : CertTree := (.branch false t105319 [(2,t105320),(4,t105321),(5,t105322)])
theorem t66266_ok : checkTreeNode 11 72 9 [2,4,0,1,0,0,3,8,7,5] [] [] t66266 = true := by
  dsimp only [t66266, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t105319_ok,t105320_ok,t105321_ok,t105322_ok]
  decide +kernel
def t66265 : CertTree := (.branch false t105315 [(2,t105316),(4,t105317),(7,t105318)])
theorem t66265_ok : checkTreeNode 11 72 9 [2,4,0,1,0,8,3,0,7,5] [] [] t66265 = true := by
  dsimp only [t66265, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t105315_ok,t105316_ok,t105317_ok,t105318_ok]
  decide +kernel
def t66264 : CertTree := (.advance 3 5 t105314)
theorem t66264_ok : checkTreeNode 11 72 9 [2,4,0,1,8,0,3,0,7,5] [] [] t66264 = true := by
  dsimp only [t66264, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t105314_ok]
  decide +kernel
def t66263 : CertTree := (.conflictDup 1 3 8 10)
theorem t66263_ok : checkTreeNode 11 72 9 [2,4,8,1,0,0,3,0,7,5] [] [] t66263 = true := by
  decide +kernel
def t66262 : CertTree := (.dual 30 [(1,p 0x54a41caa2394834518828c2),(2,p 0x54a41c89e31482c418820c2),(2,p 0xa42079a29481c318818c2),(1,p 0x1a294a)] [])
theorem t66262_ok : checkTreeNode 11 72 9 [2,4,0,1,0,0,3,0,7,5] [8] [] t66262 = true := by
  decide +kernel
def t66261 : CertTree := (.branch false t105310 [(2,t105311),(4,t105312),(5,t105313)])
theorem t66261_ok : checkTreeNode 11 72 9 [2,4,0,1,0,0,3,7,8,5] [] [] t66261 = true := by
  dsimp only [t66261, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t105310_ok,t105311_ok,t105312_ok,t105313_ok]
  decide +kernel
def t66260 : CertTree := (.dual 6 [(1,p 0x2a525029271e394824418820c2)] [])
theorem t66260_ok : checkTreeNode 11 72 9 [2,4,0,1,0,8,3,7,0,5] [] [] t66260 = true := by
  decide +kernel
def t66259 : CertTree := (.dual 16 [(1,p 0x54a4a0524e4c831441882c518828c2),(1,p 0x54a4a0524e44731431882c418820c2),(3,p 0x4a52)] [])
theorem t66259_ok : checkTreeNode 11 72 9 [2,4,0,1,8,0,3,7,0,5] [] [] t66259 = true := by
  decide +kernel
def t66258 : CertTree := (.dual 30 [(1,p 0x54a4a0524e5511ca40c51852882942),(2,p 0x1529281493913c62902946),(2,p 0x54a4a079a2948),(1,p 0x29291a294a)] [])
theorem t66258_ok : checkTreeNode 11 72 9 [2,4,8,1,0,0,3,7,0,5] [] [] t66258 = true := by
  decide +kernel
def t66257 : CertTree := (.dual 30 [(1,p 0xa94940a49caa2394834518828c2),(2,p 0xa94940a49c89e31482c418820c2),(2,p 0x54a4a079a29481c318818c2),(1,p 0x29291a294a)] [])
theorem t66257_ok : checkTreeNode 11 72 9 [2,4,0,1,0,0,3,7,0,5] [8] [] t66257 = true := by
  decide +kernel
def t66256 : CertTree := (.branch false t105306 [(2,t105307),(4,t105308),(7,t105309)])
theorem t66256_ok : checkTreeNode 11 72 9 [2,4,0,1,0,7,3,0,8,5] [] [] t66256 = true := by
  dsimp only [t66256, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t105306_ok,t105307_ok,t105308_ok,t105309_ok]
  decide +kernel
def t66255 : CertTree := (.dual 6 [(1,p 0x2a525029271e394824418820c2)] [])
theorem t66255_ok : checkTreeNode 11 72 9 [2,4,0,1,0,7,3,8,0,5] [] [] t66255 = true := by
  decide +kernel
def t66254 : CertTree := (.dual 10 [(1,p 0x2aa94838a418420a34518828c2),(2,p 0x4a52)] [])
theorem t66254_ok : checkTreeNode 11 72 9 [2,4,0,1,8,7,3,0,0,5] [] [] t66254 = true := by
  decide +kernel
def t66253 : CertTree := (.dual 10000 [(3333,p 0x55121071a2948),(1667,p 0xaa2420e)] [])
theorem t66253_ok : checkTreeNode 11 72 9 [2,4,8,1,0,7,3,0,0,5] [] [] t66253 = true := by
  decide +kernel
def t66252 : CertTree := (.dual 30 [(1,p 0xaaa520e290622394834518828c2),(2,p 0xaaa520e21061e31482c418820c2),(2,p 0x1529081a29481c318818c2),(1,p 0xa4a4294a)] [])
theorem t66252_ok : checkTreeNode 11 72 9 [2,4,0,1,0,7,3,0,0,5] [8] [] t66252 = true := by
  decide +kernel
def t35081 : CertTree := (.branch false t66279 [(1,t66280),(2,t66281),(5,t66282),(7,t66283)])
theorem t35081_ok : checkTreeNode 11 72 8 [2,0,0,1,6,0,3,0,4,5] [] [] t35081 = true := by
  dsimp only [t35081, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t66279_ok,t66280_ok,t66281_ok,t66282_ok,t66283_ok]
  decide +kernel
def t35080 : CertTree := (.branch false t66274 [(1,t66275),(4,t66276),(5,t66277),(7,t66278)])
theorem t35080_ok : checkTreeNode 11 72 8 [2,0,6,1,0,0,3,0,4,5] [] [] t35080 = true := by
  dsimp only [t35080, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t66274_ok,t66275_ok,t66276_ok,t66277_ok,t66278_ok]
  decide +kernel
def t35079 : CertTree := (.dual 2 [(1,p 0xf2c529020c6)] [])
theorem t35079_ok : checkTreeNode 11 72 8 [2,6,0,1,0,0,3,7,4,5] [] [] t35079 = true := by
  decide +kernel
def t35078 : CertTree := (.advance 0 2 t66273)
theorem t35078_ok : checkTreeNode 11 72 8 [2,6,0,1,0,7,3,0,4,5] [] [] t35078 = true := by
  dsimp only [t35078, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t66273_ok]
  decide +kernel
def t35077 : CertTree := (.conflictDup 0 2 3 5)
theorem t35077_ok : checkTreeNode 11 72 8 [2,6,0,1,7,0,3,0,4,5] [] [] t35077 = true := by
  decide +kernel
def t35076 : CertTree := (.conflictDup 0 2 2 4)
theorem t35076_ok : checkTreeNode 11 72 8 [2,6,7,1,0,0,3,0,4,5] [] [] t35076 = true := by
  decide +kernel
def t35075 : CertTree := (.dual 30 [(1,p 0x54a41caa2394834518828c2),(2,p 0x54a41c89e31482c418820c2),(2,p 0xa42079a29481c318818c2),(1,p 0x1a294a)] [])
theorem t35075_ok : checkTreeNode 11 72 8 [2,6,0,1,0,0,3,0,4,5] [7] [] t35075 = true := by
  decide +kernel
def t35074 : CertTree := (.branch false t66268 [(2,t66269),(4,t66270),(5,t66271),(7,t66272)])
theorem t35074_ok : checkTreeNode 11 72 8 [2,5,0,1,0,0,3,0,4,6] [] [] t35074 = true := by
  dsimp only [t35074, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t66268_ok,t66269_ok,t66270_ok,t66271_ok,t66272_ok]
  decide +kernel
def t35073 : CertTree := (.advance 0 2 t66267)
theorem t35073_ok : checkTreeNode 11 72 8 [2,6,0,1,0,0,3,4,0,5] [] [] t35073 = true := by
  dsimp only [t35073, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t66267_ok]
  decide +kernel
def t35072 : CertTree := (.branch false t66262 [(2,t66263),(4,t66264),(5,t66265),(7,t66266)])
theorem t35072_ok : checkTreeNode 11 72 8 [2,4,0,1,0,0,3,0,7,5] [] [] t35072 = true := by
  dsimp only [t35072, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t66262_ok,t66263_ok,t66264_ok,t66265_ok,t66266_ok]
  decide +kernel
def t35071 : CertTree := (.branch false t66257 [(2,t66258),(4,t66259),(5,t66260),(8,t66261)])
theorem t35071_ok : checkTreeNode 11 72 8 [2,4,0,1,0,0,3,7,0,5] [] [] t35071 = true := by
  dsimp only [t35071, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t66257_ok,t66258_ok,t66259_ok,t66260_ok,t66261_ok]
  decide +kernel
def t35070 : CertTree := (.branch false t66252 [(2,t66253),(4,t66254),(7,t66255),(8,t66256)])
theorem t35070_ok : checkTreeNode 11 72 8 [2,4,0,1,0,7,3,0,0,5] [] [] t35070 = true := by
  dsimp only [t35070, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t66252_ok,t66253_ok,t66254_ok,t66255_ok,t66256_ok]
  decide +kernel
def t35069 : CertTree := (.dual 10000 [(741,p 0xaaa520e4c831441882c518828c2),(370,p 0xaaa520e44731439882c518828c2),(2593,p 0x4a52)] [])
theorem t35069_ok : checkTreeNode 11 72 8 [2,4,0,1,7,0,3,0,0,5] [] [] t35069 = true := by
  decide +kernel
def t35068 : CertTree := (.dual 8 [(1,p 0x1554841c79a2948),(1,p 0x1544841c79a2948),(1,p 0x1544841c7962948)] [])
theorem t35068_ok : checkTreeNode 11 72 8 [2,4,7,1,0,0,3,0,0,5] [] [] t35068 = true := by
  decide +kernel
def t35067 : CertTree := (.dual 30 [(1,p 0x1554a41caa2394834518828c2),(2,p 0x1554a41c89e31482c418820c2),(2,p 0x54a42079a29481c318818c2),(1,p 0x29291a294a)] [])
theorem t35067_ok : checkTreeNode 11 72 8 [2,4,0,1,0,0,3,0,0,5] [7] [] t35067 = true := by
  decide +kernel
def t15658 : CertTree := (.conflictDup 6 8 8 10)
theorem t15658_ok : checkTreeNode 11 72 7 [2,0,0,1,0,0,3,6,4,5] [] [] t15658 = true := by
  decide +kernel
def t15657 : CertTree := (.conflictDup 5 7 8 10)
theorem t15657_ok : checkTreeNode 11 72 7 [2,0,0,1,0,6,3,0,4,5] [] [] t15657 = true := by
  decide +kernel
def t15656 : CertTree := (.advance 3 5 t35081)
theorem t15656_ok : checkTreeNode 11 72 7 [2,0,0,1,6,0,3,0,4,5] [] [] t15656 = true := by
  dsimp only [t15656, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t35081_ok]
  decide +kernel
def t15655 : CertTree := (.advance 2 4 t35080)
theorem t15655_ok : checkTreeNode 11 72 7 [2,0,6,1,0,0,3,0,4,5] [] [] t15655 = true := by
  dsimp only [t15655, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t35080_ok]
  decide +kernel
def t15654 : CertTree := (.branch false t35075 [(2,t35076),(4,t35077),(5,t35078),(7,t35079)])
theorem t15654_ok : checkTreeNode 11 72 7 [2,6,0,1,0,0,3,0,4,5] [] [] t15654 = true := by
  dsimp only [t15654, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t35075_ok,t35076_ok,t35077_ok,t35078_ok,t35079_ok]
  decide +kernel
def t15653 : CertTree := (.dual 30 [(1,p 0xa9483954472906962882),(2,p 0xa9483913c62905922082),(2,p 0x14840f34529038e1882),(1,p 0xd14a50a1082)] [])
theorem t15653_ok : checkTreeNode 11 72 7 [2,0,0,1,0,0,3,0,4,5] [6] [] t15653 = true := by
  decide +kernel
def t15652 : CertTree := (.advance 0 2 t35074)
theorem t15652_ok : checkTreeNode 11 72 7 [2,5,0,1,0,0,3,0,4,6] [] [] t15652 = true := by
  dsimp only [t15652, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t35074_ok]
  decide +kernel
def t15651 : CertTree := (.dual 10004 [(78,p 0x15294914a40a51caa6494834618828c2),(310,p 0x15294914a40a51c99e31482c418820c2),(620,p 0x15294914a40a51c99a31482c418820c2),(310,p 0x15294914a40a51c89a31482c418820c2),(232,p 0x15294914a40d34629020c6),(698,p 0xa94a48a5206962948),(1861,p 0x5294)] [])
theorem t15651_ok : checkTreeNode 11 72 7 [2,5,0,1,0,0,3,6,4,0] [] [] t15651 = true := by
  decide +kernel
def t15650 : CertTree := (.dual 20 [(1,p 0x1529492a520e25061e39482c418820c2),(1,p 0x1529492a4a0e21061e39482c418820c2),(1,p 0x1529492a4a0e21061e394824418820c2),(3,p 0x5294)] [])
theorem t15650_ok : checkTreeNode 11 72 7 [2,5,0,1,0,6,3,0,4,0] [] [] t15650 = true := by
  decide +kernel
def t15649 : CertTree := (.conflictDup 0 2 3 5)
theorem t15649_ok : checkTreeNode 11 72 7 [2,5,0,1,6,0,3,0,4,0] [] [] t15649 = true := by
  decide +kernel
def t15648 : CertTree := (.conflictDup 0 2 2 4)
theorem t15648_ok : checkTreeNode 11 72 7 [2,5,6,1,0,0,3,0,4,0] [] [] t15648 = true := by
  decide +kernel
def t15647 : CertTree := (.dual 30 [(1,p 0x2a529254a41caa2394834518828c2),(2,p 0x2a529254a41c89e31482c418820c2),(2,p 0xa94a48a42079a29481c318818c2),(1,p 0x1529491a294a),(9,p 0x5294)] [])
theorem t15647_ok : checkTreeNode 11 72 7 [2,5,0,1,0,0,3,0,4,0] [6] [] t15647 = true := by
  decide +kernel
def t15646 : CertTree := (.dual 2 [(1,p 0xf2c529048a1082)] [])
theorem t15646_ok : checkTreeNode 11 72 7 [2,0,0,1,0,0,3,4,6,5] [] [] t15646 = true := by
  decide +kernel
def t15645 : CertTree := (.dual 20 [(1,p 0xa94940a49c524c4482905922082),(1,p 0x54a4a0524e3c62905922082),(1,p 0x54a4a0524e3c62904922082)] [])
theorem t15645_ok : checkTreeNode 11 72 7 [2,0,0,1,0,6,3,4,0,5] [] [] t15645 = true := by
  decide +kernel
def t15644 : CertTree := (.conflictDup 3 5 6 8)
theorem t15644_ok : checkTreeNode 11 72 7 [2,0,0,1,6,0,3,4,0,5] [] [] t15644 = true := by
  decide +kernel
def t15643 : CertTree := (.conflictDup 2 4 6 8)
theorem t15643_ok : checkTreeNode 11 72 7 [2,0,6,1,0,0,3,4,0,5] [] [] t15643 = true := by
  decide +kernel
def t15642 : CertTree := (.advance 6 8 t35073)
theorem t15642_ok : checkTreeNode 11 72 7 [2,6,0,1,0,0,3,4,0,5] [] [] t15642 = true := by
  dsimp only [t15642, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t35073_ok]
  decide +kernel
def t15641 : CertTree := (.dual 30 [(1,p 0x1529281493954472906962882),(2,p 0x1529281493913c62905922082),(2,p 0xa94940f34529038e1882),(1,p 0x14948d14a50a1082)] [])
theorem t15641_ok : checkTreeNode 11 72 7 [2,0,0,1,0,0,3,4,0,5] [6] [] t15641 = true := by
  decide +kernel
def t15640 : CertTree := (.branch false t35067 [(2,t35068),(4,t35069),(5,t35070),(7,t35071),(8,t35072)])
theorem t15640_ok : checkTreeNode 11 72 7 [2,4,0,1,0,0,3,0,0,5] [] [] t15640 = true := by
  dsimp only [t15640, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t35067_ok,t35068_ok,t35069_ok,t35070_ok,t35071_ok,t35072_ok]
  decide +kernel
def t5368 : CertTree := (.branch false t15653 [(1,t15654),(2,t15655),(4,t15656),(5,t15657),(7,t15658)])
theorem t5368_ok : checkTreeNode 11 72 6 [2,0,0,1,0,0,3,0,4,5] [] [] t5368 = true := by
  dsimp only [t5368, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t15653_ok,t15654_ok,t15655_ok,t15656_ok,t15657_ok,t15658_ok]
  decide +kernel
def t5367 : CertTree := (.dual 10000 [(111,p 0x2a5292294814a3934472905922082),(333,p 0x2a5292294814a3933c62905922082),(667,p 0x2a5292294814a3913c62905922082),(333,p 0x2a5292294814a39134529048a1082),(778,p 0x2a5292294814a38d2c529048a1082),(556,p 0xa94a48d14a50a1082)] [])
theorem t5367_ok : checkTreeNode 11 72 6 [2,0,0,1,0,0,3,5,4,0] [] [] t5367 = true := by
  decide +kernel
def t5366 : CertTree := (.dual 8 [(1,p 0x2a529254a41c4a0c3c72906922082),(1,p 0x294a0a1082)] [])
theorem t5366_ok : checkTreeNode 11 72 6 [2,0,0,1,0,5,3,0,4,0] [] [] t5366 = true := by
  decide +kernel
def t5365 : CertTree := (.dual 9999 [(667,p 0x2a529254a41c98e62873105962082),(666,p 0x2a529254a41c88e62873105922082),(1334,p 0xa5281084),(3333,p 0x5294)] [])
theorem t5365_ok : checkTreeNode 11 72 6 [2,0,0,1,5,0,3,0,4,0] [] [] t5365 = true := by
  decide +kernel
def t5364 : CertTree := (.dual 10000 [(385,p 0x2a529254a41c99e39481ca3162882),(1153,p 0x2a529254941c89a314814a3122082),(385,p 0xa528318c),(4615,p 0x5294)] [])
theorem t5364_ok : checkTreeNode 11 72 6 [2,0,5,1,0,0,3,0,4,0] [] [] t5364 = true := by
  decide +kernel
def t5363 : CertTree := (.branch false t15647 [(2,t15648),(4,t15649),(5,t15650),(7,t15651),(9,t15652)])
theorem t5363_ok : checkTreeNode 11 72 6 [2,5,0,1,0,0,3,0,4,0] [] [] t5363 = true := by
  dsimp only [t5363, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t15647_ok,t15648_ok,t15649_ok,t15650_ok,t15651_ok,t15652_ok]
  decide +kernel
def t5362 : CertTree := (.dual 30 [(1,p 0x54a524a9483954472906962882),(2,p 0x54a524a9483913c62905922082),(2,p 0x15294914840f34529038e1882),(1,p 0xa94a48d14a50a1082),(9,p 0x5294)] [])
theorem t5362_ok : checkTreeNode 11 72 6 [2,0,0,1,0,0,3,0,4,0] [5] [] t5362 = true := by
  decide +kernel
def t5361 : CertTree := (.branch false t15641 [(1,t15642),(2,t15643),(4,t15644),(5,t15645),(8,t15646)])
theorem t5361_ok : checkTreeNode 11 72 6 [2,0,0,1,0,0,3,4,0,5] [] [] t5361 = true := by
  dsimp only [t5361, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t15641_ok,t15642_ok,t15643_ok,t15644_ok,t15645_ok,t15646_ok]
  decide +kernel
def t5360 : CertTree := (.dual 10000 [(111,p 0x2a5292294814a3934472905922082),(333,p 0x2a5292294814a3933c62905922082),(667,p 0x2a5292294814a3913c62905922082),(333,p 0x2a5292294814a39134529048a1082),(778,p 0x2a5292294814a38d2c529048a1082),(556,p 0xa94a48d14a50a1082)] [])
theorem t5360_ok : checkTreeNode 11 72 6 [2,0,0,1,0,0,3,4,5,0] [] [] t5360 = true := by
  decide +kernel
def t5359 : CertTree := (.dual 10001 [(263,p 0x2aa94940a49c524c4472906962882),(1053,p 0x1554a4a0524e3c62905922082),(789,p 0x2a525214a50a1082),(2895,p 0x5294)] [])
theorem t5359_ok : checkTreeNode 11 72 6 [2,0,0,1,0,5,3,4,0,0] [] [] t5359 = true := by
  decide +kernel
def t5358 : CertTree := (.dual 9998 [(816,p 0x2aa94940a49c99062883106962882),(102,p 0x2aa94940a49c88e62873105962882),(102,p 0x1554a4a068c62863105962882),(1837,p 0x5494a41084),(1429,p 0x2a4a52)] [])
theorem t5358_ok : checkTreeNode 11 72 6 [2,0,0,1,5,0,3,4,0,0] [] [] t5358 = true := by
  decide +kernel
def t5357 : CertTree := (.dual 30 [(1,p 0x2aa94940a49caa2394818a3162882),(2,p 0x2aa94940a49c89e314814a3122082),(2,p 0xaaa52503cd14a40e1882),(1,p 0xa94948d14a50a1082),(9,p 0x5294)] [])
theorem t5357_ok : checkTreeNode 11 72 6 [2,0,5,1,0,0,3,4,0,0] [] [] t5357 = true := by
  decide +kernel
def t5356 : CertTree := (.conflictDup 0 2 6 8)
theorem t5356_ok : checkTreeNode 11 72 6 [2,5,0,1,0,0,3,4,0,0] [] [] t5356 = true := by
  decide +kernel
def t5355 : CertTree := (.dual 30 [(1,p 0x55529281493954472906962882),(2,p 0x55529281493913c62905922082),(2,p 0x2aa94940f34529038e1882),(1,p 0xa94948d14a50a1082),(9,p 0x5294)] [])
theorem t5355_ok : checkTreeNode 11 72 6 [2,0,0,1,0,0,3,4,0,0] [5] [] t5355 = true := by
  decide +kernel
def t5354 : CertTree := (.advance 0 2 t15640)
theorem t5354_ok : checkTreeNode 11 72 6 [2,4,0,1,0,0,3,0,0,5] [] [] t5354 = true := by
  dsimp only [t5354, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t15640_ok]
  decide +kernel
def t5353 : CertTree := (.dual 9999 [(667,p 0x2a529254a41c99e39482c518820c2),(666,p 0x2a529254a41c89e39482c418820c2),(4667,p 0x5294)] [])
theorem t5353_ok : checkTreeNode 11 72 6 [2,4,0,1,0,0,3,0,5,0] [] [] t5353 = true := by
  decide +kernel
def t5352 : CertTree := (.dual 9999 [(667,p 0x2aa94940a49c99e39482c518820c2),(666,p 0x2aa94940a49c89e39482c418820c2),(1334,p 0x2a4a52),(3333,p 0x5294)] [])
theorem t5352_ok : checkTreeNode 11 72 6 [2,4,0,1,0,0,3,5,0,0] [] [] t5352 = true := by
  decide +kernel
def t5351 : CertTree := (.dual 9999 [(667,p 0x2aaaa520e25061e39482c518820c2),(666,p 0x2aaaa520e21061e39482c418820c2),(1334,p 0x2a4a52),(3333,p 0x5294)] [])
theorem t5351_ok : checkTreeNode 11 72 6 [2,4,0,1,0,5,3,0,0,0] [] [] t5351 = true := by
  decide +kernel
def t5350 : CertTree := (.conflictDup 0 2 3 5)
theorem t5350_ok : checkTreeNode 11 72 6 [2,4,0,1,5,0,3,0,0,0] [] [] t5350 = true := by
  decide +kernel
def t5349 : CertTree := (.conflictDup 0 2 2 4)
theorem t5349_ok : checkTreeNode 11 72 6 [2,4,5,1,0,0,3,0,0,0] [] [] t5349 = true := by
  decide +kernel
def t5348 : CertTree := (.dual 30 [(1,p 0x55554a41caa2394834518828c2),(2,p 0x55554a41c89e31482c418820c2),(2,p 0x1554a42079a29481c318818c2),(1,p 0x1529291a294a),(9,p 0x5294)] [])
theorem t5348_ok : checkTreeNode 11 72 6 [2,4,0,1,0,0,3,0,0,0] [5] [] t5348 = true := by
  decide +kernel
def t1432 : CertTree := (.branch false t5362 [(1,t5363),(2,t5364),(4,t5365),(5,t5366),(7,t5367),(9,t5368)])
theorem t1432_ok : checkTreeNode 11 72 5 [2,0,0,1,0,0,3,0,4,0] [] [] t1432 = true := by
  dsimp only [t1432, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t5362_ok,t5363_ok,t5364_ok,t5365_ok,t5366_ok,t5367_ok,t5368_ok]
  decide +kernel
def t1431 : CertTree := (.branch false t5355 [(1,t5356),(2,t5357),(4,t5358),(5,t5359),(8,t5360),(9,t5361)])
theorem t1431_ok : checkTreeNode 11 72 5 [2,0,0,1,0,0,3,4,0,0] [] [] t1431 = true := by
  dsimp only [t1431, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t5355_ok,t5356_ok,t5357_ok,t5358_ok,t5359_ok,t5360_ok,t5361_ok]
  decide +kernel
def t1430 : CertTree := (.dual 8 [(1,p 0x55554a41c4a0c3c72906922082),(1,p 0x1525290a1082)] [])
theorem t1430_ok : checkTreeNode 11 72 5 [2,0,0,1,0,4,3,0,0,0] [] [] t1430 = true := by
  decide +kernel
def t1429 : CertTree := (.dual 10003 [(526,p 0x55554a41c99062883106962882),(527,p 0x55554a41c89062873105962882),(526,p 0x55321080a1082),(263,p 0x1525290a1082),(2369,p 0x2a4a52),(2631,p 0x5294)] [])
theorem t1429_ok : checkTreeNode 11 72 5 [2,0,0,1,4,0,3,0,0,0] [] [] t1429 = true := by
  decide +kernel
def t1428 : CertTree := (.dual 10000 [(263,p 0x55554a41c99e39481ca3162882),(921,p 0x55554a41c89a314818a3122082),(132,p 0x55554941c79a314818a3122082),(263,p 0x5554c841c796294814a3122082),(658,p 0x5494a4318c),(526,p 0x2a4a52),(3158,p 0x5294)] [])
theorem t1428_ok : checkTreeNode 11 72 5 [2,0,4,1,0,0,3,0,0,0] [] [] t1428 = true := by
  decide +kernel
def t1427 : CertTree := (.branch false t5348 [(2,t5349),(4,t5350),(5,t5351),(7,t5352),(8,t5353),(9,t5354)])
theorem t1427_ok : checkTreeNode 11 72 5 [2,4,0,1,0,0,3,0,0,0] [] [] t1427 = true := by
  dsimp only [t1427, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t5348_ok,t5349_ok,t5350_ok,t5351_ok,t5352_ok,t5353_ok,t5354_ok]
  decide +kernel
end Pure11L72
