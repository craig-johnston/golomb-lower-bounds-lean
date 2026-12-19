import Pure11L72C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000

namespace Pure11L72
open LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge
open LeapsInBounds.Golomb
def t230595 : CertTree := (.conflictDup 0 4 5 9)
theorem t230595_ok : checkTreeNode 11 72 20 [5,1,19,4,9,3,11,7,8,2] [] [] t230595 = true := by
  decide +kernel
def t230594 : CertTree := (.dual 30 [(1,p 0x34518828c2),(2,p 0x2c418820c2),(2,p 0x1c318818c2)] [])
theorem t230594_ok : checkTreeNode 11 72 20 [5,1,0,4,9,3,11,7,8,2] [19] [] t230594 = true := by
  decide +kernel
def t230515 : CertTree := (.branch false t230594 [(2,t230595)])
theorem t230515_ok : checkTreeNode 11 72 19 [5,1,0,4,9,3,11,7,8,2] [] [] t230515 = true := by
  dsimp only [t230515, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t230594_ok,t230595_ok]
  decide +kernel
def t230202 : CertTree := (.advance 6 8 t230515)
theorem t230202_ok : checkTreeNode 11 72 18 [5,1,0,4,9,3,11,7,8,2] [] [] t230202 = true := by
  dsimp only [t230202, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t230515_ok]
  decide +kernel
def t229544 : CertTree := (.advance 7 10 t230202)
theorem t229544_ok : checkTreeNode 11 72 17 [5,1,0,4,9,3,11,7,8,2] [] [] t229544 = true := by
  dsimp only [t229544, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t230202_ok]
  decide +kernel
def t227861 : CertTree := (.advance 3 6 t229544)
theorem t227861_ok : checkTreeNode 11 72 16 [5,1,0,4,9,3,11,7,8,2] [] [] t227861 = true := by
  dsimp only [t227861, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t229544_ok]
  decide +kernel
def t224644 : CertTree := (.conflictDup 1 4 7 10)
theorem t224644_ok : checkTreeNode 11 72 15 [5,1,14,4,8,3,13,10,7,2] [] [] t224644 = true := by
  decide +kernel
def t224643 : CertTree := (.dual 10 [(1,p 0x34518828c2)] [])
theorem t224643_ok : checkTreeNode 11 72 15 [5,1,0,4,8,3,13,10,7,2] [14] [] t224643 = true := by
  decide +kernel
def t224642 : CertTree := (.conflictDup 4 7 7 9)
theorem t224642_ok : checkTreeNode 11 72 15 [5,1,0,4,8,3,10,14,7,2] [] [] t224642 = true := by
  decide +kernel
def t224641 : CertTree := (.conflictDup 1 3 3 6)
theorem t224641_ok : checkTreeNode 11 72 15 [5,1,14,4,8,3,10,0,7,2] [] [] t224641 = true := by
  decide +kernel
def t224640 : CertTree := (.dual 2 [(1,p 0x21080e18c4)] [])
theorem t224640_ok : checkTreeNode 11 72 15 [5,1,0,4,8,3,10,0,7,2] [14] [] t224640 = true := by
  decide +kernel
def t224639 : CertTree := (.advance 7 9 t227861)
theorem t224639_ok : checkTreeNode 11 72 15 [5,1,0,4,9,3,11,7,8,2] [] [] t224639 = true := by
  dsimp only [t224639, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t227861_ok]
  decide +kernel
def t217283 : CertTree := (.branch false t224643 [(2,t224644)])
theorem t217283_ok : checkTreeNode 11 72 14 [5,1,0,4,8,3,13,10,7,2] [] [] t217283 = true := by
  dsimp only [t217283, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t224643_ok,t224644_ok]
  decide +kernel
def t217282 : CertTree := (.conflictDup 0 3 7 10)
theorem t217282_ok : checkTreeNode 11 72 14 [5,1,13,4,8,3,0,10,7,2] [] [] t217282 = true := by
  decide +kernel
def t217281 : CertTree := (.dual 4 [(1,p 0xf1ce61220c4)] [])
theorem t217281_ok : checkTreeNode 11 72 14 [5,1,0,4,8,3,0,10,7,2] [13] [] t217281 = true := by
  decide +kernel
def t217280 : CertTree := (.branch false t224640 [(2,t224641),(7,t224642)])
theorem t217280_ok : checkTreeNode 11 72 14 [5,1,0,4,8,3,10,0,7,2] [] [] t217280 = true := by
  dsimp only [t217280, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t224640_ok,t224641_ok,t224642_ok]
  decide +kernel
def t217279 : CertTree := (.advance 5 7 t224639)
theorem t217279_ok : checkTreeNode 11 72 14 [5,1,0,4,9,3,11,7,8,2] [] [] t217279 = true := by
  dsimp only [t217279, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t224639_ok]
  decide +kernel
def t202446 : CertTree := (.conflictDup 3 6 6 8)
theorem t202446_ok : checkTreeNode 11 72 13 [6,1,0,4,10,3,5,12,9,2] [] [] t202446 = true := by
  decide +kernel
def t202445 : CertTree := (.conflictDup 1 3 4 6)
theorem t202445_ok : checkTreeNode 11 72 13 [6,1,12,4,10,3,5,0,9,2] [] [] t202445 = true := by
  decide +kernel
def t202444 : CertTree := (.dual 30 [(1,p 0xa94838a418420a34518828c2),(2,p 0x54a41c420c2c418820c2),(2,p 0x52101c318818c2)] [])
theorem t202444_ok : checkTreeNode 11 72 13 [6,1,0,4,10,3,5,0,9,2] [12] [] t202444 = true := by
  decide +kernel
def t202443 : CertTree := (.conflictDup 3 6 7 10)
theorem t202443_ok : checkTreeNode 11 72 13 [5,1,0,4,12,3,8,10,7,2] [] [] t202443 = true := by
  decide +kernel
def t202442 : CertTree := (.conflictDup 1 4 7 9)
theorem t202442_ok : checkTreeNode 11 72 13 [5,1,12,4,0,3,8,10,7,2] [] [] t202442 = true := by
  decide +kernel
def t202441 : CertTree := (.dual 30 [(1,p 0x22394834518828c2),(2,p 0x1e31482c418820c2),(2,p 0x1a29481c318818c2),(1,p 0x294a)] [])
theorem t202441_ok : checkTreeNode 11 72 13 [5,1,0,4,0,3,8,10,7,2] [12] [] t202441 = true := by
  decide +kernel
def t202440 : CertTree := (.conflictDup 4 7 7 10)
theorem t202440_ok : checkTreeNode 11 72 13 [5,1,0,4,10,3,8,12,7,2] [] [] t202440 = true := by
  decide +kernel
def t202439 : CertTree := (.conflictDup 1 3 4 6)
theorem t202439_ok : checkTreeNode 11 72 13 [5,1,12,4,10,3,8,0,7,2] [] [] t202439 = true := by
  decide +kernel
def t202438 : CertTree := (.dual 30 [(1,p 0xa94838a418420a34518828c2),(2,p 0x54a41c420c2c418820c2),(2,p 0x52101c318818c2)] [])
theorem t202438_ok : checkTreeNode 11 72 13 [5,1,0,4,10,3,8,0,7,2] [12] [] t202438 = true := by
  decide +kernel
def t202437 : CertTree := (.branch false t217281 [(2,t217282),(6,t217283)])
theorem t202437_ok : checkTreeNode 11 72 13 [5,1,0,4,8,3,0,10,7,2] [] [] t202437 = true := by
  dsimp only [t202437, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t217281_ok,t217282_ok,t217283_ok]
  decide +kernel
def t202436 : CertTree := (.advance 5 7 t217280)
theorem t202436_ok : checkTreeNode 11 72 13 [5,1,0,4,8,3,10,0,7,2] [] [] t202436 = true := by
  dsimp only [t202436, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t217280_ok]
  decide +kernel
def t202435 : CertTree := (.advance 3 5 t217279)
theorem t202435_ok : checkTreeNode 11 72 13 [5,1,0,4,9,3,11,7,8,2] [] [] t202435 = true := by
  dsimp only [t202435, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t217279_ok]
  decide +kernel
def t202434 : CertTree := (.conflictDup 3 6 7 10)
theorem t202434_ok : checkTreeNode 11 72 13 [5,1,0,4,12,3,7,8,9,2] [] [] t202434 = true := by
  decide +kernel
def t202433 : CertTree := (.conflictDup 1 4 7 9)
theorem t202433_ok : checkTreeNode 11 72 13 [5,1,12,4,0,3,7,8,9,2] [] [] t202433 = true := by
  decide +kernel
def t202432 : CertTree := (.dual 30 [(1,p 0x22394834518828c2),(2,p 0x1e31482c418820c2),(2,p 0x1a29481c318818c2),(1,p 0x294a)] [])
theorem t202432_ok : checkTreeNode 11 72 13 [5,1,0,4,0,3,7,8,9,2] [12] [] t202432 = true := by
  decide +kernel
def t176085 : CertTree := (.branch false t202444 [(2,t202445),(7,t202446)])
theorem t176085_ok : checkTreeNode 11 72 12 [6,1,0,4,10,3,5,0,9,2] [] [] t176085 = true := by
  dsimp only [t176085, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t202444_ok,t202445_ok,t202446_ok]
  decide +kernel
def t176084 : CertTree := (.conflictDup 3 5 7 9)
theorem t176084_ok : checkTreeNode 11 72 12 [5,1,0,4,11,3,10,8,7,2] [] [] t176084 = true := by
  decide +kernel
def t176083 : CertTree := (.conflictDup 0 3 7 10)
theorem t176083_ok : checkTreeNode 11 72 12 [5,1,11,4,0,3,10,8,7,2] [] [] t176083 = true := by
  decide +kernel
def t176082 : CertTree := (.dual 30 [(1,p 0x22394834518828c2),(2,p 0x1e31482c418820c2),(2,p 0x1a29481c318818c2),(1,p 0x294a)] [])
theorem t176082_ok : checkTreeNode 11 72 12 [5,1,0,4,0,3,10,8,7,2] [11] [] t176082 = true := by
  decide +kernel
def t176081 : CertTree := (.branch false t202441 [(2,t202442),(4,t202443)])
theorem t176081_ok : checkTreeNode 11 72 12 [5,1,0,4,0,3,8,10,7,2] [] [] t176081 = true := by
  dsimp only [t176081, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t202441_ok,t202442_ok,t202443_ok]
  decide +kernel
def t176080 : CertTree := (.branch false t202438 [(2,t202439),(7,t202440)])
theorem t176080_ok : checkTreeNode 11 72 12 [5,1,0,4,10,3,8,0,7,2] [] [] t176080 = true := by
  dsimp only [t176080, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t202438_ok,t202439_ok,t202440_ok]
  decide +kernel
def t176079 : CertTree := (.advance 3 5 t202437)
theorem t176079_ok : checkTreeNode 11 72 12 [5,1,0,4,8,3,0,10,7,2] [] [] t176079 = true := by
  dsimp only [t176079, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t202437_ok]
  decide +kernel
def t176078 : CertTree := (.advance 3 5 t202436)
theorem t176078_ok : checkTreeNode 11 72 12 [5,1,0,4,8,3,10,0,7,2] [] [] t176078 = true := by
  dsimp only [t176078, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t202436_ok]
  decide +kernel
def t176077 : CertTree := (.conflictDup 3 5 7 9)
theorem t176077_ok : checkTreeNode 11 72 12 [5,1,0,4,11,3,9,7,8,2] [] [] t176077 = true := by
  decide +kernel
def t176076 : CertTree := (.conflictDup 0 3 7 10)
theorem t176076_ok : checkTreeNode 11 72 12 [5,1,11,4,0,3,9,7,8,2] [] [] t176076 = true := by
  decide +kernel
def t176075 : CertTree := (.dual 30 [(1,p 0x22394834518828c2),(2,p 0x1e31482c418820c2),(2,p 0x1a29481c318818c2),(1,p 0x294a)] [])
theorem t176075_ok : checkTreeNode 11 72 12 [5,1,0,4,0,3,9,7,8,2] [11] [] t176075 = true := by
  decide +kernel
def t176074 : CertTree := (.advance 4 6 t202435)
theorem t176074_ok : checkTreeNode 11 72 12 [5,1,0,4,9,3,11,7,8,2] [] [] t176074 = true := by
  dsimp only [t176074, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t202435_ok]
  decide +kernel
def t176073 : CertTree := (.conflictDup 0 3 7 10)
theorem t176073_ok : checkTreeNode 11 72 12 [5,1,11,4,9,3,0,7,8,2] [] [] t176073 = true := by
  decide +kernel
def t176072 : CertTree := (.dual 30 [(1,p 0xa94730839439c834518828c2),(2,p 0x54839839ca2c418820c2),(2,p 0x1e39cc1c318818c2),(1,p 0x39ce)] [])
theorem t176072_ok : checkTreeNode 11 72 12 [5,1,0,4,9,3,0,7,8,2] [11] [] t176072 = true := by
  decide +kernel
def t176071 : CertTree := (.branch false t202432 [(2,t202433),(4,t202434)])
theorem t176071_ok : checkTreeNode 11 72 12 [5,1,0,4,0,3,7,8,9,2] [] [] t176071 = true := by
  dsimp only [t176071, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t202432_ok,t202433_ok,t202434_ok]
  decide +kernel
def t141595 : CertTree := (.conflictDup 5 7 7 10)
theorem t141595_ok : checkTreeNode 11 72 11 [8,1,0,4,0,3,10,6,5,2] [] [] t141595 = true := by
  decide +kernel
def t141594 : CertTree := (.conflictDup 4 6 7 10)
theorem t141594_ok : checkTreeNode 11 72 11 [8,1,0,4,10,3,0,6,5,2] [] [] t141594 = true := by
  decide +kernel
def t141593 : CertTree := (.conflictDup 1 3 7 9)
theorem t141593_ok : checkTreeNode 11 72 11 [8,1,10,4,0,3,0,6,5,2] [] [] t141593 = true := by
  decide +kernel
def t141592 : CertTree := (.dual 30 [(1,p 0x1528e622394834518828c2),(2,p 0x1520e61e31482c418820c2),(2,p 0xf1ce61a29481c318818c2),(1,p 0x739c294a)] [])
theorem t141592_ok : checkTreeNode 11 72 11 [8,1,0,4,0,3,0,6,5,2] [10] [] t141592 = true := by
  decide +kernel
def t141591 : CertTree := (.dual 6 [(1,p 0x1e394824418820c2)] [])
theorem t141591_ok : checkTreeNode 11 72 11 [6,1,0,4,0,3,5,10,9,2] [] [] t141591 = true := by
  decide +kernel
def t141590 : CertTree := (.advance 8 10 t176085)
theorem t141590_ok : checkTreeNode 11 72 11 [6,1,0,4,10,3,5,0,9,2] [] [] t141590 = true := by
  dsimp only [t141590, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t176085_ok]
  decide +kernel
def t141589 : CertTree := (.conflictDup 1 3 8 10)
theorem t141589_ok : checkTreeNode 11 72 11 [6,1,10,4,0,3,5,0,9,2] [] [] t141589 = true := by
  decide +kernel
def t141588 : CertTree := (.dual 30 [(1,p 0x2a520e290622394834518828c2),(2,p 0x2a520e21061e31482c418820c2),(2,p 0x29081a29481c318818c2),(1,p 0x294a)] [])
theorem t141588_ok : checkTreeNode 11 72 11 [6,1,0,4,0,3,5,0,9,2] [10] [] t141588 = true := by
  decide +kernel
def t141587 : CertTree := (.dual 13 [(1,p 0x2239482c418820c2),(1,p 0x1e314824418820c2)] [])
theorem t141587_ok : checkTreeNode 11 72 11 [6,1,0,4,0,3,5,9,10,2] [] [] t141587 = true := by
  decide +kernel
def t141586 : CertTree := (.conflictDup 3 5 6 8)
theorem t141586_ok : checkTreeNode 11 72 11 [6,1,0,4,10,3,5,9,0,2] [] [] t141586 = true := by
  decide +kernel
def t141585 : CertTree := (.conflictDup 2 4 6 8)
theorem t141585_ok : checkTreeNode 11 72 11 [6,1,10,4,0,3,5,9,0,2] [] [] t141585 = true := by
  decide +kernel
def t141584 : CertTree := (.dual 30 [(1,p 0x54a4a0524e292622394834518828c2),(2,p 0x2a525029271e31482c418820c2),(2,p 0x1529281a29481c318818c2),(1,p 0xa4a4294a)] [])
theorem t141584_ok : checkTreeNode 11 72 11 [6,1,0,4,0,3,5,9,0,2] [10] [] t141584 = true := by
  decide +kernel
def t141583 : CertTree := (.branch false t176082 [(2,t176083),(4,t176084)])
theorem t141583_ok : checkTreeNode 11 72 11 [5,1,0,4,0,3,10,8,7,2] [] [] t141583 = true := by
  dsimp only [t141583, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t176082_ok,t176083_ok,t176084_ok]
  decide +kernel
def t141582 : CertTree := (.conflictDup 3 6 7 10)
theorem t141582_ok : checkTreeNode 11 72 11 [5,1,0,4,10,3,0,8,7,2] [] [] t141582 = true := by
  decide +kernel
def t141581 : CertTree := (.conflictDup 1 4 7 9)
theorem t141581_ok : checkTreeNode 11 72 11 [5,1,10,4,0,3,0,8,7,2] [] [] t141581 = true := by
  decide +kernel
def t141580 : CertTree := (.dual 10002 [(833,p 0x1320e61e314824418820c2),(834,p 0x111ce61a314824418820c2),(2500,p 0x739c294a)] [])
theorem t141580_ok : checkTreeNode 11 72 11 [5,1,0,4,0,3,0,8,7,2] [10] [] t141580 = true := by
  decide +kernel
def t141579 : CertTree := (.advance 5 7 t176081)
theorem t141579_ok : checkTreeNode 11 72 11 [5,1,0,4,0,3,8,10,7,2] [] [] t141579 = true := by
  dsimp only [t141579, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t176081_ok]
  decide +kernel
def t141578 : CertTree := (.advance 5 7 t176080)
theorem t141578_ok : checkTreeNode 11 72 11 [5,1,0,4,10,3,8,0,7,2] [] [] t141578 = true := by
  dsimp only [t141578, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t176080_ok]
  decide +kernel
def t141577 : CertTree := (.conflictDup 1 3 5 7)
theorem t141577_ok : checkTreeNode 11 72 11 [5,1,10,4,0,3,8,0,7,2] [] [] t141577 = true := by
  decide +kernel
def t141576 : CertTree := (.dual 10003 [(1429,p 0x2a520e21061e314824418820c2),(714,p 0x14a50e18c4),(2143,p 0x294a)] [])
theorem t141576_ok : checkTreeNode 11 72 11 [5,1,0,4,0,3,8,0,7,2] [10] [] t141576 = true := by
  decide +kernel
def t141575 : CertTree := (.advance 4 6 t176079)
theorem t141575_ok : checkTreeNode 11 72 11 [5,1,0,4,8,3,0,10,7,2] [] [] t141575 = true := by
  dsimp only [t141575, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t176079_ok]
  decide +kernel
def t141574 : CertTree := (.advance 4 6 t176078)
theorem t141574_ok : checkTreeNode 11 72 11 [5,1,0,4,8,3,10,0,7,2] [] [] t141574 = true := by
  dsimp only [t141574, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t176078_ok]
  decide +kernel
def t141573 : CertTree := (.conflictDup 1 3 4 6)
theorem t141573_ok : checkTreeNode 11 72 11 [5,1,10,4,8,3,0,0,7,2] [] [] t141573 = true := by
  decide +kernel
def t141572 : CertTree := (.dual 30 [(1,p 0x2aa94730839439c834518828c2),(2,p 0x1554839839ca2c418820c2),(2,p 0xa9e39cc1c318818c2),(1,p 0x39ce)] [])
theorem t141572_ok : checkTreeNode 11 72 11 [5,1,0,4,8,3,0,0,7,2] [10] [] t141572 = true := by
  decide +kernel
def t141571 : CertTree := (.branch false t176075 [(2,t176076),(4,t176077)])
theorem t141571_ok : checkTreeNode 11 72 11 [5,1,0,4,0,3,9,7,8,2] [] [] t141571 = true := by
  dsimp only [t141571, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t176075_ok,t176076_ok,t176077_ok]
  decide +kernel
def t141570 : CertTree := (.branch false t176072 [(2,t176073),(6,t176074)])
theorem t141570_ok : checkTreeNode 11 72 11 [5,1,0,4,9,3,0,7,8,2] [] [] t141570 = true := by
  dsimp only [t141570, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t176072_ok,t176073_ok,t176074_ok]
  decide +kernel
def t141569 : CertTree := (.advance 8 10 t176071)
theorem t141569_ok : checkTreeNode 11 72 11 [5,1,0,4,0,3,7,8,9,2] [] [] t141569 = true := by
  dsimp only [t141569, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t176071_ok]
  decide +kernel
def t102187 : CertTree := (.branch false t141592 [(2,t141593),(4,t141594),(6,t141595)])
theorem t102187_ok : checkTreeNode 11 72 10 [8,1,0,4,0,3,0,6,5,2] [] [] t102187 = true := by
  dsimp only [t102187, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t141592_ok,t141593_ok,t141594_ok,t141595_ok]
  decide +kernel
def t102186 : CertTree := (.dual 5 [(1,p 0x1e314824418818c2)] [])
theorem t102186_ok : checkTreeNode 11 72 10 [6,1,0,4,0,3,9,5,8,2] [] [] t102186 = true := by
  decide +kernel
def t102185 : CertTree := (.conflictDup 3 5 7 9)
theorem t102185_ok : checkTreeNode 11 72 10 [6,1,0,4,9,3,0,5,8,2] [] [] t102185 = true := by
  decide +kernel
def t102184 : CertTree := (.conflictDup 1 3 8 10)
theorem t102184_ok : checkTreeNode 11 72 10 [6,1,9,4,0,3,0,5,8,2] [] [] t102184 = true := by
  decide +kernel
def t102183 : CertTree := (.dual 30 [(1,p 0x1528e622394834518828c2),(2,p 0x1520e61e31482c418820c2),(2,p 0xf1ce61a29481c318818c2),(1,p 0x739c294a)] [])
theorem t102183_ok : checkTreeNode 11 72 10 [6,1,0,4,0,3,0,5,8,2] [9] [] t102183 = true := by
  decide +kernel
def t102182 : CertTree := (.conflictDup 5 7 8 10)
theorem t102182_ok : checkTreeNode 11 72 10 [6,1,0,4,0,3,8,5,9,2] [] [] t102182 = true := by
  decide +kernel
def t102181 : CertTree := (.conflictDup 3 5 6 8)
theorem t102181_ok : checkTreeNode 11 72 10 [6,1,0,4,9,3,8,5,0,2] [] [] t102181 = true := by
  decide +kernel
def t102180 : CertTree := (.conflictDup 2 4 6 8)
theorem t102180_ok : checkTreeNode 11 72 10 [6,1,9,4,0,3,8,5,0,2] [] [] t102180 = true := by
  decide +kernel
def t102179 : CertTree := (.dual 30 [(1,p 0x54a4a0524e292622394834518828c2),(2,p 0x2a525029271e31482c418820c2),(2,p 0x1529281a29481c318818c2),(1,p 0xa4a4294a)] [])
theorem t102179_ok : checkTreeNode 11 72 10 [6,1,0,4,0,3,8,5,0,2] [9] [] t102179 = true := by
  decide +kernel
def t102178 : CertTree := (.conflictDup 4 6 8 10)
theorem t102178_ok : checkTreeNode 11 72 10 [6,1,0,4,8,3,0,5,9,2] [] [] t102178 = true := by
  decide +kernel
def t102177 : CertTree := (.conflictDup 3 5 5 7)
theorem t102177_ok : checkTreeNode 11 72 10 [6,1,0,4,8,3,9,5,0,2] [] [] t102177 = true := by
  decide +kernel
def t102176 : CertTree := (.dual 30 [(1,p 0x54a4a0a94730839439c8),(2,p 0x2a525054839839ca),(2,p 0x1529281e39cc),(1,p 0xa4a439ce)] [])
theorem t102176_ok : checkTreeNode 11 72 10 [6,1,9,4,8,3,0,5,0,2] [] [] t102176 = true := by
  decide +kernel
def t102175 : CertTree := (.dual 30 [(1,p 0x54a4a0a94730839439c834518828c2),(2,p 0x2a525054839839ca2c418820c2),(2,p 0x1529281e39cc1c318818c2),(1,p 0xa4a439ce)] [])
theorem t102175_ok : checkTreeNode 11 72 10 [6,1,0,4,8,3,0,5,0,2] [9] [] t102175 = true := by
  decide +kernel
def t102174 : CertTree := (.branch false t141588 [(2,t141589),(4,t141590),(7,t141591)])
theorem t102174_ok : checkTreeNode 11 72 10 [6,1,0,4,0,3,5,0,9,2] [] [] t102174 = true := by
  dsimp only [t102174, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t141588_ok,t141589_ok,t141590_ok,t141591_ok]
  decide +kernel
def t102173 : CertTree := (.branch false t141584 [(2,t141585),(4,t141586),(8,t141587)])
theorem t102173_ok : checkTreeNode 11 72 10 [6,1,0,4,0,3,5,9,0,2] [] [] t102173 = true := by
  dsimp only [t102173, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t141584_ok,t141585_ok,t141586_ok,t141587_ok]
  decide +kernel
def t102172 : CertTree := (.dual 11 [(1,p 0x5552907148308414420834618828c2)] [])
theorem t102172_ok : checkTreeNode 11 72 10 [6,1,0,4,9,3,5,0,0,2] [] [] t102172 = true := by
  decide +kernel
def t102171 : CertTree := (.dual 10001 [(1667,p 0xaa2420e21061e2948),(1666,p 0x1544841c294a),(1667,p 0x548420294a)] [])
theorem t102171_ok : checkTreeNode 11 72 10 [6,1,9,4,0,3,5,0,0,2] [] [] t102171 = true := by
  decide +kernel
def t102170 : CertTree := (.dual 30 [(1,p 0xaaa520e290622394834518828c2),(2,p 0xaaa520e21061e31482c418820c2),(2,p 0x1529081a29481c318818c2),(1,p 0xa4a4294a)] [])
theorem t102170_ok : checkTreeNode 11 72 10 [6,1,0,4,0,3,5,0,0,2] [9] [] t102170 = true := by
  decide +kernel
def t102169 : CertTree := (.branch false t141580 [(2,t141581),(4,t141582),(6,t141583)])
theorem t102169_ok : checkTreeNode 11 72 10 [5,1,0,4,0,3,0,8,7,2] [] [] t102169 = true := by
  dsimp only [t102169, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t141580_ok,t141581_ok,t141582_ok,t141583_ok]
  decide +kernel
def t102168 : CertTree := (.branch false t141576 [(2,t141577),(4,t141578),(7,t141579)])
theorem t102168_ok : checkTreeNode 11 72 10 [5,1,0,4,0,3,8,0,7,2] [] [] t102168 = true := by
  dsimp only [t102168, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t141576_ok,t141577_ok,t141578_ok,t141579_ok]
  decide +kernel
def t102167 : CertTree := (.branch false t141572 [(2,t141573),(6,t141574),(7,t141575)])
theorem t102167_ok : checkTreeNode 11 72 10 [5,1,0,4,8,3,0,0,7,2] [] [] t102167 = true := by
  dsimp only [t102167, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t141572_ok,t141573_ok,t141574_ok,t141575_ok]
  decide +kernel
def t102166 : CertTree := (.advance 8 10 t141571)
theorem t102166_ok : checkTreeNode 11 72 10 [5,1,0,4,0,3,9,7,8,2] [] [] t102166 = true := by
  dsimp only [t102166, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t141571_ok]
  decide +kernel
def t102165 : CertTree := (.advance 8 10 t141570)
theorem t102165_ok : checkTreeNode 11 72 10 [5,1,0,4,9,3,0,7,8,2] [] [] t102165 = true := by
  dsimp only [t102165, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t141570_ok]
  decide +kernel
def t102164 : CertTree := (.conflictDup 1 3 8 10)
theorem t102164_ok : checkTreeNode 11 72 10 [5,1,9,4,0,3,0,7,8,2] [] [] t102164 = true := by
  decide +kernel
def t102163 : CertTree := (.dual 30 [(1,p 0x1528e622394834518828c2),(2,p 0x1520e61e31482c418820c2),(2,p 0xf1ce61a29481c318818c2),(1,p 0x739c294a)] [])
theorem t102163_ok : checkTreeNode 11 72 10 [5,1,0,4,0,3,0,7,8,2] [9] [] t102163 = true := by
  decide +kernel
def t102162 : CertTree := (.conflictDup 5 7 8 10)
theorem t102162_ok : checkTreeNode 11 72 10 [5,1,0,4,0,3,8,7,9,2] [] [] t102162 = true := by
  decide +kernel
def t102161 : CertTree := (.dual 8 [(1,p 0xa94940a49c524c2c518820c2)] [])
theorem t102161_ok : checkTreeNode 11 72 10 [5,1,0,4,9,3,8,7,0,2] [] [] t102161 = true := by
  decide +kernel
def t102160 : CertTree := (.conflictDup 0 3 6 8)
theorem t102160_ok : checkTreeNode 11 72 10 [5,1,9,4,0,3,8,7,0,2] [] [] t102160 = true := by
  decide +kernel
def t102159 : CertTree := (.dual 30 [(1,p 0x54a4a0524e292622394834518828c2),(2,p 0x2a525029271e31482c418820c2),(2,p 0x1529281a29481c318818c2),(1,p 0xa4a4294a)] [])
theorem t102159_ok : checkTreeNode 11 72 10 [5,1,0,4,0,3,8,7,0,2] [9] [] t102159 = true := by
  decide +kernel
def t102158 : CertTree := (.conflictDup 4 6 8 10)
theorem t102158_ok : checkTreeNode 11 72 10 [5,1,0,4,8,3,0,7,9,2] [] [] t102158 = true := by
  decide +kernel
def t102157 : CertTree := (.conflictDup 3 5 5 7)
theorem t102157_ok : checkTreeNode 11 72 10 [5,1,0,4,8,3,9,7,0,2] [] [] t102157 = true := by
  decide +kernel
def t102156 : CertTree := (.conflictDup 0 3 3 6)
theorem t102156_ok : checkTreeNode 11 72 10 [5,1,9,4,8,3,0,7,0,2] [] [] t102156 = true := by
  decide +kernel
def t102155 : CertTree := (.dual 30 [(1,p 0x54a4a0a94730839439c834518828c2),(2,p 0x2a525054839839ca2c418820c2),(2,p 0x1529281e39cc1c318818c2),(1,p 0xa4a439ce)] [])
theorem t102155_ok : checkTreeNode 11 72 10 [5,1,0,4,8,3,0,7,0,2] [9] [] t102155 = true := by
  decide +kernel
def t102154 : CertTree := (.advance 5 7 t141569)
theorem t102154_ok : checkTreeNode 11 72 10 [5,1,0,4,0,3,7,8,9,2] [] [] t102154 = true := by
  dsimp only [t102154, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t141569_ok]
  decide +kernel
def t102153 : CertTree := (.dual 8 [(1,p 0xa94940a49c524c2c518820c2)] [])
theorem t102153_ok : checkTreeNode 11 72 10 [5,1,0,4,9,3,7,8,0,2] [] [] t102153 = true := by
  decide +kernel
def t102152 : CertTree := (.conflictDup 0 3 6 8)
theorem t102152_ok : checkTreeNode 11 72 10 [5,1,9,4,0,3,7,8,0,2] [] [] t102152 = true := by
  decide +kernel
def t102151 : CertTree := (.dual 30 [(1,p 0x54a4a0524e292622394834518828c2),(2,p 0x2a525029271e31482c418820c2),(2,p 0x1529281a29481c318818c2),(1,p 0xa4a4294a)] [])
theorem t102151_ok : checkTreeNode 11 72 10 [5,1,0,4,0,3,7,8,0,2] [9] [] t102151 = true := by
  decide +kernel
def t102150 : CertTree := (.conflictDup 4 6 8 10)
theorem t102150_ok : checkTreeNode 11 72 10 [5,1,0,4,8,3,7,0,9,2] [] [] t102150 = true := by
  decide +kernel
def t102149 : CertTree := (.dual 8 [(1,p 0xa94940a49c524c2c518820c2)] [])
theorem t102149_ok : checkTreeNode 11 72 10 [5,1,0,4,8,3,7,9,0,2] [] [] t102149 = true := by
  decide +kernel
def t102148 : CertTree := (.conflictDup 1 3 5 7)
theorem t102148_ok : checkTreeNode 11 72 10 [5,1,9,4,8,3,7,0,0,2] [] [] t102148 = true := by
  decide +kernel
def t102147 : CertTree := (.dual 30 [(1,p 0x2aa94838a418420a34518828c2),(2,p 0x1554a41c420c2c418820c2),(2,p 0x2a52101c318818c2),(1,p 0x5252)] [])
theorem t102147_ok : checkTreeNode 11 72 10 [5,1,0,4,8,3,7,0,0,2] [9] [] t102147 = true := by
  decide +kernel
def t102146 : CertTree := (.conflictDup 3 5 8 10)
theorem t102146_ok : checkTreeNode 11 72 10 [5,1,0,4,7,3,0,8,9,2] [] [] t102146 = true := by
  decide +kernel
def t102145 : CertTree := (.dual 10000 [(909,p 0x15292814938a498524a34618828c2),(455,p 0x5252)] [])
theorem t102145_ok : checkTreeNode 11 72 10 [5,1,0,4,7,3,9,8,0,2] [] [] t102145 = true := by
  decide +kernel
def t102144 : CertTree := (.conflictDup 1 3 4 6)
theorem t102144_ok : checkTreeNode 11 72 10 [5,1,9,4,7,3,0,8,0,2] [] [] t102144 = true := by
  decide +kernel
def t102143 : CertTree := (.dual 30 [(1,p 0x54a4a0a94730839439c834518828c2),(2,p 0x2a525054839839ca2c418820c2),(2,p 0x1529281e39cc1c318818c2),(1,p 0xa4a439ce)] [])
theorem t102143_ok : checkTreeNode 11 72 10 [5,1,0,4,7,3,0,8,0,2] [9] [] t102143 = true := by
  decide +kernel
def t63121 : CertTree := (.conflictDup 5 7 7 9)
theorem t63121_ok : checkTreeNode 11 72 9 [0,1,0,4,0,3,8,6,5,2] [] [] t63121 = true := by
  decide +kernel
def t63120 : CertTree := (.conflictDup 4 6 7 9)
theorem t63120_ok : checkTreeNode 11 72 9 [0,1,0,4,8,3,0,6,5,2] [] [] t63120 = true := by
  decide +kernel
def t63119 : CertTree := (.conflictDup 1 4 7 10)
theorem t63119_ok : checkTreeNode 11 72 9 [0,1,8,4,0,3,0,6,5,2] [] [] t63119 = true := by
  decide +kernel
def t63118 : CertTree := (.advance 0 2 t102187)
theorem t63118_ok : checkTreeNode 11 72 9 [8,1,0,4,0,3,0,6,5,2] [] [] t63118 = true := by
  dsimp only [t63118, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t102187_ok]
  decide +kernel
def t63117 : CertTree := (.dual 30 [(1,p 0x2a51cc44729068a310b),(2,p 0x2a41cc3c62905883109),(2,p 0x1e39cc3452903863107),(1,p 0x1ce70a5285),(9,p 0x3)] [])
theorem t63117_ok : checkTreeNode 11 72 9 [0,1,0,4,0,3,0,6,5,2] [8] [] t63117 = true := by
  decide +kernel
def t63116 : CertTree := (.branch false t102183 [(2,t102184),(4,t102185),(6,t102186)])
theorem t63116_ok : checkTreeNode 11 72 9 [6,1,0,4,0,3,0,5,8,2] [] [] t63116 = true := by
  dsimp only [t63116, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t102183_ok,t102184_ok,t102185_ok,t102186_ok]
  decide +kernel
def t63115 : CertTree := (.branch false t102179 [(2,t102180),(4,t102181),(8,t102182)])
theorem t63115_ok : checkTreeNode 11 72 9 [6,1,0,4,0,3,8,5,0,2] [] [] t63115 = true := by
  dsimp only [t63115, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t102179_ok,t102180_ok,t102181_ok,t102182_ok]
  decide +kernel
def t63114 : CertTree := (.branch false t102175 [(2,t102176),(6,t102177),(8,t102178)])
theorem t63114_ok : checkTreeNode 11 72 9 [6,1,0,4,8,3,0,5,0,2] [] [] t63114 = true := by
  dsimp only [t63114, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t102175_ok,t102176_ok,t102177_ok,t102178_ok]
  decide +kernel
def t63113 : CertTree := (.dual 10000 [(833,p 0x2a525044839868c520528c2944),(1667,p 0xa94941120e61a2948)] [])
theorem t63113_ok : checkTreeNode 11 72 9 [6,1,8,4,0,3,0,5,0,2] [] [] t63113 = true := by
  decide +kernel
def t63112 : CertTree := (.dual 30 [(1,p 0xa94941528e622394834518828c2),(2,p 0xa94941520e61e31482c418820c2),(2,p 0xa94940f1ce61a29481c318818c2),(1,p 0x14948739c294a)] [])
theorem t63112_ok : checkTreeNode 11 72 9 [6,1,0,4,0,3,0,5,0,2] [8] [] t63112 = true := by
  decide +kernel
def t63111 : CertTree := (.branch false t102170 [(2,t102171),(4,t102172),(7,t102173),(8,t102174)])
theorem t63111_ok : checkTreeNode 11 72 9 [6,1,0,4,0,3,5,0,0,2] [] [] t63111 = true := by
  dsimp only [t63111, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t102170_ok,t102171_ok,t102172_ok,t102173_ok,t102174_ok]
  decide +kernel
def t63110 : CertTree := (.advance 8 10 t102169)
theorem t63110_ok : checkTreeNode 11 72 9 [5,1,0,4,0,3,0,8,7,2] [] [] t63110 = true := by
  dsimp only [t63110, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t102169_ok]
  decide +kernel
def t63109 : CertTree := (.advance 8 10 t102168)
theorem t63109_ok : checkTreeNode 11 72 9 [5,1,0,4,0,3,8,0,7,2] [] [] t63109 = true := by
  dsimp only [t63109, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t102168_ok]
  decide +kernel
def t63108 : CertTree := (.advance 8 10 t102167)
theorem t63108_ok : checkTreeNode 11 72 9 [5,1,0,4,8,3,0,0,7,2] [] [] t63108 = true := by
  dsimp only [t63108, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t102167_ok]
  decide +kernel
def t63107 : CertTree := (.conflictDup 1 3 8 10)
theorem t63107_ok : checkTreeNode 11 72 9 [5,1,8,4,0,3,0,0,7,2] [] [] t63107 = true := by
  decide +kernel
def t63106 : CertTree := (.dual 30 [(1,p 0x55528e622394834518828c2),(2,p 0x55520e61e31482c418820c2),(2,p 0x54f1ce61a29481c318818c2),(1,p 0x739c294a)] [])
theorem t63106_ok : checkTreeNode 11 72 9 [5,1,0,4,0,3,0,0,7,2] [8] [] t63106 = true := by
  decide +kernel
def t63105 : CertTree := (.branch false t102163 [(2,t102164),(4,t102165),(6,t102166)])
theorem t63105_ok : checkTreeNode 11 72 9 [5,1,0,4,0,3,0,7,8,2] [] [] t63105 = true := by
  dsimp only [t63105, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t102163_ok,t102164_ok,t102165_ok,t102166_ok]
  decide +kernel
def t63104 : CertTree := (.branch false t102159 [(2,t102160),(4,t102161),(8,t102162)])
theorem t63104_ok : checkTreeNode 11 72 9 [5,1,0,4,0,3,8,7,0,2] [] [] t63104 = true := by
  dsimp only [t63104, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t102159_ok,t102160_ok,t102161_ok,t102162_ok]
  decide +kernel
def t63103 : CertTree := (.branch false t102155 [(2,t102156),(6,t102157),(8,t102158)])
theorem t63103_ok : checkTreeNode 11 72 9 [5,1,0,4,8,3,0,7,0,2] [] [] t63103 = true := by
  dsimp only [t63103, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t102155_ok,t102156_ok,t102157_ok,t102158_ok]
  decide +kernel
def t63102 : CertTree := (.dual 10000 [(833,p 0x2a525044839868c520528c2944),(1667,p 0xa94941120e61a2948)] [])
theorem t63102_ok : checkTreeNode 11 72 9 [5,1,8,4,0,3,0,7,0,2] [] [] t63102 = true := by
  decide +kernel
def t63101 : CertTree := (.dual 30 [(1,p 0xa94941528e622394834518828c2),(2,p 0xa94941520e61e31482c418820c2),(2,p 0xa94940f1ce61a29481c318818c2),(1,p 0x14948739c294a)] [])
theorem t63101_ok : checkTreeNode 11 72 9 [5,1,0,4,0,3,0,7,0,2] [8] [] t63101 = true := by
  decide +kernel
def t63100 : CertTree := (.conflictDup 5 7 8 10)
theorem t63100_ok : checkTreeNode 11 72 9 [5,1,0,4,0,3,7,0,8,2] [] [] t63100 = true := by
  decide +kernel
def t63099 : CertTree := (.branch false t102151 [(2,t102152),(4,t102153),(8,t102154)])
theorem t63099_ok : checkTreeNode 11 72 9 [5,1,0,4,0,3,7,8,0,2] [] [] t63099 = true := by
  dsimp only [t63099, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t102151_ok,t102152_ok,t102153_ok,t102154_ok]
  decide +kernel
def t63098 : CertTree := (.branch false t102147 [(2,t102148),(7,t102149),(8,t102150)])
theorem t63098_ok : checkTreeNode 11 72 9 [5,1,0,4,8,3,7,0,0,2] [] [] t63098 = true := by
  dsimp only [t63098, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t102147_ok,t102148_ok,t102149_ok,t102150_ok]
  decide +kernel
def t63097 : CertTree := (.dual 10000 [(3333,p 0x55121071a2948),(1667,p 0xaa2420e)] [])
theorem t63097_ok : checkTreeNode 11 72 9 [5,1,8,4,0,3,7,0,0,2] [] [] t63097 = true := by
  decide +kernel
def t63096 : CertTree := (.dual 30 [(1,p 0xaaa520e290622394834518828c2),(2,p 0xaaa520e21061e31482c418820c2),(2,p 0x1529081a29481c318818c2),(1,p 0xa4a4294a)] [])
theorem t63096_ok : checkTreeNode 11 72 9 [5,1,0,4,0,3,7,0,0,2] [8] [] t63096 = true := by
  decide +kernel
def t63095 : CertTree := (.conflictDup 4 6 8 10)
theorem t63095_ok : checkTreeNode 11 72 9 [5,1,0,4,7,3,0,0,8,2] [] [] t63095 = true := by
  decide +kernel
def t63094 : CertTree := (.branch false t102143 [(2,t102144),(6,t102145),(8,t102146)])
theorem t63094_ok : checkTreeNode 11 72 9 [5,1,0,4,7,3,0,8,0,2] [] [] t63094 = true := by
  dsimp only [t63094, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t102143_ok,t102144_ok,t102145_ok,t102146_ok]
  decide +kernel
def t63093 : CertTree := (.conflictDup 3 5 5 7)
theorem t63093_ok : checkTreeNode 11 72 9 [5,1,0,4,7,3,8,0,0,2] [] [] t63093 = true := by
  decide +kernel
def t63092 : CertTree := (.conflictDup 0 3 3 6)
theorem t63092_ok : checkTreeNode 11 72 9 [5,1,8,4,7,3,0,0,0,2] [] [] t63092 = true := by
  decide +kernel
def t63091 : CertTree := (.dual 30 [(1,p 0xaaaa94730839439c834518828c2),(2,p 0x55554839839ca2c418820c2),(2,p 0x2aa9e39cc1c318818c2),(1,p 0xa4a439ce)] [])
theorem t63091_ok : checkTreeNode 11 72 9 [5,1,0,4,7,3,0,0,0,2] [8] [] t63091 = true := by
  decide +kernel
def t32213 : CertTree := (.branch false t63117 [(0,t63118),(2,t63119),(4,t63120),(6,t63121)])
theorem t32213_ok : checkTreeNode 11 72 8 [0,1,0,4,0,3,0,6,5,2] [] [] t32213 = true := by
  dsimp only [t32213, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t63117_ok,t63118_ok,t63119_ok,t63120_ok,t63121_ok]
  decide +kernel
def t32212 : CertTree := (.dual 30 [(1,p 0x44729068a310b),(2,p 0x3c62905883109),(2,p 0x3452903863107),(1,p 0xa5285),(9,p 0x3)] [])
theorem t32212_ok : checkTreeNode 11 72 8 [0,1,0,4,0,3,7,5,6,2] [] [] t32212 = true := by
  decide +kernel
def t32211 : CertTree := (.conflictDup 3 5 7 9)
theorem t32211_ok : checkTreeNode 11 72 8 [0,1,0,4,7,3,0,5,6,2] [] [] t32211 = true := by
  decide +kernel
def t32210 : CertTree := (.conflictDup 1 3 8 10)
theorem t32210_ok : checkTreeNode 11 72 8 [0,1,7,4,0,3,0,5,6,2] [] [] t32210 = true := by
  decide +kernel
def t32209 : CertTree := (.conflictDup 0 2 8 10)
theorem t32209_ok : checkTreeNode 11 72 8 [7,1,0,4,0,3,0,5,6,2] [] [] t32209 = true := by
  decide +kernel
def t32208 : CertTree := (.dual 30 [(1,p 0x2a51cc44729068a310b),(2,p 0x2a41cc3c62905883109),(2,p 0x1e39cc3452903863107),(1,p 0x1ce70a5285),(9,p 0x3)] [])
theorem t32208_ok : checkTreeNode 11 72 8 [0,1,0,4,0,3,0,5,6,2] [7] [] t32208 = true := by
  decide +kernel
def t32207 : CertTree := (.branch false t63112 [(2,t63113),(4,t63114),(6,t63115),(8,t63116)])
theorem t32207_ok : checkTreeNode 11 72 8 [6,1,0,4,0,3,0,5,0,2] [] [] t32207 = true := by
  dsimp only [t32207, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t63112_ok,t63113_ok,t63114_ok,t63115_ok,t63116_ok]
  decide +kernel
def t32206 : CertTree := (.advance 5 7 t63111)
theorem t32206_ok : checkTreeNode 11 72 8 [6,1,0,4,0,3,5,0,0,2] [] [] t32206 = true := by
  dsimp only [t32206, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t63111_ok]
  decide +kernel
def t32205 : CertTree := (.branch false t63106 [(2,t63107),(4,t63108),(6,t63109),(7,t63110)])
theorem t32205_ok : checkTreeNode 11 72 8 [5,1,0,4,0,3,0,0,7,2] [] [] t32205 = true := by
  dsimp only [t32205, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t63106_ok,t63107_ok,t63108_ok,t63109_ok,t63110_ok]
  decide +kernel
def t32204 : CertTree := (.branch false t63101 [(2,t63102),(4,t63103),(6,t63104),(8,t63105)])
theorem t32204_ok : checkTreeNode 11 72 8 [5,1,0,4,0,3,0,7,0,2] [] [] t32204 = true := by
  dsimp only [t32204, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t63101_ok,t63102_ok,t63103_ok,t63104_ok,t63105_ok]
  decide +kernel
def t32203 : CertTree := (.branch false t63096 [(2,t63097),(4,t63098),(7,t63099),(8,t63100)])
theorem t32203_ok : checkTreeNode 11 72 8 [5,1,0,4,0,3,7,0,0,2] [] [] t32203 = true := by
  dsimp only [t32203, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t63096_ok,t63097_ok,t63098_ok,t63099_ok,t63100_ok]
  decide +kernel
def t32202 : CertTree := (.branch false t63091 [(2,t63092),(6,t63093),(7,t63094),(8,t63095)])
theorem t32202_ok : checkTreeNode 11 72 8 [5,1,0,4,7,3,0,0,0,2] [] [] t32202 = true := by
  dsimp only [t32202, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t63091_ok,t63092_ok,t63093_ok,t63094_ok,t63095_ok]
  decide +kernel
def t32201 : CertTree := (.dual 10001 [(1667,p 0x1555120e61a2948),(1666,p 0x1544f1ce61a2948)] [])
theorem t32201_ok : checkTreeNode 11 72 8 [5,1,7,4,0,3,0,0,0,2] [] [] t32201 = true := by
  decide +kernel
def t32200 : CertTree := (.dual 30 [(1,p 0x1555528e622394834518828c2),(2,p 0x1555520e61e31482c418820c2),(2,p 0x1554f1ce61a29481c318818c2),(1,p 0x14948739c294a)] [])
theorem t32200_ok : checkTreeNode 11 72 8 [5,1,0,4,0,3,0,0,0,2] [7] [] t32200 = true := by
  decide +kernel
def t13583 : CertTree := (.advance 8 10 t32213)
theorem t13583_ok : checkTreeNode 11 72 7 [0,1,0,4,0,3,0,6,5,2] [] [] t13583 = true := by
  dsimp only [t13583, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t32213_ok]
  decide +kernel
def t13582 : CertTree := (.dual 10000 [(556,p 0x54a41c520c3c729068c3109),(555,p 0x54a41c520c3c729058a3109),(2778,p 0x5)] [])
theorem t13582_ok : checkTreeNode 11 72 7 [0,1,0,4,0,3,6,0,5,2] [] [] t13582 = true := by
  decide +kernel
def t13581 : CertTree := (.dual 9998 [(833,p 0x55528e610728739068c310d),(834,p 0x88e7385),(833,p 0x108405),(833,p 0x5)] [])
theorem t13581_ok : checkTreeNode 11 72 7 [0,1,0,4,6,3,0,0,5,2] [] [] t13581 = true := by
  decide +kernel
def t13580 : CertTree := (.conflictDup 1 3 8 10)
theorem t13580_ok : checkTreeNode 11 72 7 [0,1,6,4,0,3,0,0,5,2] [] [] t13580 = true := by
  decide +kernel
def t13579 : CertTree := (.conflictDup 0 2 8 10)
theorem t13579_ok : checkTreeNode 11 72 7 [6,1,0,4,0,3,0,0,5,2] [] [] t13579 = true := by
  decide +kernel
def t13578 : CertTree := (.dual 30 [(1,p 0xaaa51cc44729068a310b),(2,p 0xaaa41cc3c62905883109),(2,p 0xa9e39cc3452903863107),(1,p 0x1ce70a5285),(9,p 0x3)] [])
theorem t13578_ok : checkTreeNode 11 72 7 [0,1,0,4,0,3,0,0,5,2] [6] [] t13578 = true := by
  decide +kernel
def t13577 : CertTree := (.branch false t32208 [(0,t32209),(2,t32210),(4,t32211),(6,t32212)])
theorem t13577_ok : checkTreeNode 11 72 7 [0,1,0,4,0,3,0,5,6,2] [] [] t13577 = true := by
  dsimp only [t13577, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t32208_ok,t32209_ok,t32210_ok,t32211_ok,t32212_ok]
  decide +kernel
def t13576 : CertTree := (.dual 10004 [(179,p 0xa94940a49c524c44729068a310b),(535,p 0xa94940a49c524c4472905883109),(179,p 0x54a4a0524e3c62905883109),(536,p 0x54a4a0524e3c62904883109)] [])
theorem t13576_ok : checkTreeNode 11 72 7 [0,1,0,4,0,3,6,5,0,2] [] [] t13576 = true := by
  decide +kernel
def t13575 : CertTree := (.dual 9997 [(833,p 0xa94941528e610728839068c310d),(1111,p 0xa929405)] [])
theorem t13575_ok : checkTreeNode 11 72 7 [0,1,0,4,6,3,0,5,0,2] [] [] t13575 = true := by
  decide +kernel
def t13574 : CertTree := (.dual 9999 [(833,p 0xa94941524e61e314818a30a5109),(417,p 0x54a4a0990730d18a40c5189),(208,p 0x54a4a088e730d14a40a5189),(625,p 0x29290e7383),(3542,p 0x3)] [])
theorem t13574_ok : checkTreeNode 11 72 7 [0,1,6,4,0,3,0,5,0,2] [] [] t13574 = true := by
  decide +kernel
def t13573 : CertTree := (.advance 0 2 t32207)
theorem t13573_ok : checkTreeNode 11 72 7 [6,1,0,4,0,3,0,5,0,2] [] [] t13573 = true := by
  dsimp only [t13573, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t32207_ok]
  decide +kernel
def t13572 : CertTree := (.dual 30 [(1,p 0x1529282a51cc44729068a310b),(2,p 0x1529282a41cc3c62905883109),(2,p 0x1529281e39cc3452903863107),(1,p 0x52521ce70a5285),(9,p 0x3)] [])
theorem t13572_ok : checkTreeNode 11 72 7 [0,1,0,4,0,3,0,5,0,2] [6] [] t13572 = true := by
  decide +kernel
def t13571 : CertTree := (.conflictDup 5 7 8 10)
theorem t13571_ok : checkTreeNode 11 72 7 [0,1,0,4,0,3,5,0,6,2] [] [] t13571 = true := by
  decide +kernel
def t13570 : CertTree := (.dual 10004 [(179,p 0xa94940a49c524c44729068a310b),(535,p 0xa94940a49c524c4472905883109),(179,p 0x54a4a0524e3c62905883109),(536,p 0x54a4a0524e3c62904883109)] [])
theorem t13570_ok : checkTreeNode 11 72 7 [0,1,0,4,0,3,5,6,0,2] [] [] t13570 = true := by
  decide +kernel
def t13569 : CertTree := (.dual 10002 [(565,p 0x555290714830a41478e310b),(218,p 0x55529071483084144883107),(521,p 0x1544841c3863107),(783,p 0x149485)] [])
theorem t13569_ok : checkTreeNode 11 72 7 [0,1,0,4,6,3,5,0,0,2] [] [] t13569 = true := by
  decide +kernel
def t13568 : CertTree := (.dual 30 [(1,p 0xaaa520e290622394818a30a510b),(2,p 0x555290710830f18a40a5189),(2,p 0x54a42068a5207),(1,p 0x29290a5285),(9,p 0x3)] [])
theorem t13568_ok : checkTreeNode 11 72 7 [0,1,6,4,0,3,5,0,0,2] [] [] t13568 = true := by
  decide +kernel
def t13567 : CertTree := (.advance 0 2 t32206)
theorem t13567_ok : checkTreeNode 11 72 7 [6,1,0,4,0,3,5,0,0,2] [] [] t13567 = true := by
  dsimp only [t13567, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t32206_ok]
  decide +kernel
def t13566 : CertTree := (.dual 30 [(1,p 0x1554a41c520c44729068a310b),(2,p 0x1554a41c420c3c62905883109),(2,p 0x2a52103452903863107),(1,p 0x29290a5285),(9,p 0x3)] [])
theorem t13566_ok : checkTreeNode 11 72 7 [0,1,0,4,0,3,5,0,0,2] [6] [] t13566 = true := by
  decide +kernel
def t13565 : CertTree := (.branch false t32200 [(2,t32201),(4,t32202),(6,t32203),(7,t32204),(8,t32205)])
theorem t13565_ok : checkTreeNode 11 72 7 [5,1,0,4,0,3,0,0,0,2] [] [] t13565 = true := by
  dsimp only [t13565, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t32200_ok,t32201_ok,t32202_ok,t32203_ok,t32204_ok,t32205_ok]
  decide +kernel
def t4413 : CertTree := (.branch false t13578 [(0,t13579),(2,t13580),(4,t13581),(6,t13582),(7,t13583)])
theorem t4413_ok : checkTreeNode 11 72 6 [0,1,0,4,0,3,0,0,5,2] [] [] t4413 = true := by
  dsimp only [t4413, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t13578_ok,t13579_ok,t13580_ok,t13581_ok,t13582_ok,t13583_ok]
  decide +kernel
def t4412 : CertTree := (.branch false t13572 [(0,t13573),(2,t13574),(4,t13575),(6,t13576),(8,t13577)])
theorem t4412_ok : checkTreeNode 11 72 6 [0,1,0,4,0,3,0,5,0,2] [] [] t4412 = true := by
  dsimp only [t4412, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t13572_ok,t13573_ok,t13574_ok,t13575_ok,t13576_ok,t13577_ok]
  decide +kernel
def t4411 : CertTree := (.branch false t13566 [(0,t13567),(2,t13568),(4,t13569),(7,t13570),(8,t13571)])
theorem t4411_ok : checkTreeNode 11 72 6 [0,1,0,4,0,3,5,0,0,2] [] [] t4411 = true := by
  dsimp only [t4411, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t13566_ok,t13567_ok,t13568_ok,t13569_ok,t13570_ok,t13571_ok]
  decide +kernel
def t4410 : CertTree := (.dual 9999 [(909,p 0x1555520e610728739068c310b),(1818,p 0x2a88e7385),(909,p 0x9908405)] [])
theorem t4410_ok : checkTreeNode 11 72 6 [0,1,0,4,5,3,0,0,0,2] [] [] t4410 = true := by
  decide +kernel
def t4409 : CertTree := (.dual 16 [(1,p 0x1555324e61e314818a30c5109),(1,p 0x1555120e60e5287),(1,p 0x1554f1ce60c5287),(1,p 0x1544f1ce60c5287),(3,p 0x3)] [])
theorem t4409_ok : checkTreeNode 11 72 6 [0,1,5,4,0,3,0,0,0,2] [] [] t4409 = true := by
  decide +kernel
def t4408 : CertTree := (.advance 0 2 t13565)
theorem t4408_ok : checkTreeNode 11 72 6 [5,1,0,4,0,3,0,0,0,2] [] [] t4408 = true := by
  dsimp only [t4408, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t13565_ok]
  decide +kernel
def t4407 : CertTree := (.dual 30 [(1,p 0x2aaaa51cc44729068a310b),(2,p 0x2aaaa41cc3c62905883109),(2,p 0x2aa9e39cc3452903863107),(1,p 0x52521ce70a5285),(9,p 0x3)] [])
theorem t4407_ok : checkTreeNode 11 72 6 [0,1,0,4,0,3,0,0,0,2] [5] [] t4407 = true := by
  decide +kernel
def t1107 : CertTree := (.branch false t4407 [(0,t4408),(2,t4409),(4,t4410),(6,t4411),(7,t4412),(8,t4413)])
theorem t1107_ok : checkTreeNode 11 72 5 [0,1,0,4,0,3,0,0,0,2] [] [] t1107 = true := by
  dsimp only [t1107, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t4407_ok,t4408_ok,t4409_ok,t4410_ok,t4411_ok,t4412_ok,t4413_ok]
  decide +kernel
end Pure11L72
