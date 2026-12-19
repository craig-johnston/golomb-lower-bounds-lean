import Pure11L72C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000

namespace Pure11L72
open LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge
open LeapsInBounds.Golomb
def t226628 : CertTree := (.conflictDup 0 3 7 10)
theorem t226628_ok : checkTreeNode 11 72 16 [1,10,12,5,9,4,3,15,2,6] [] [] t226628 = true := by
  decide +kernel
def t226627 : CertTree := (.dual 30 [(1,p 0xa94838a418420a),(2,p 0x54a41c420c),(2,p 0x5210)] [])
theorem t226627_ok : checkTreeNode 11 72 16 [1,10,12,5,9,4,3,0,2,6] [15] [] t226627 = true := by
  decide +kernel
def t226626 : CertTree := (.conflictDup 3 6 7 10)
theorem t226626_ok : checkTreeNode 11 72 16 [1,5,8,10,12,4,3,15,2,9] [] [] t226626 = true := by
  decide +kernel
def t226625 : CertTree := (.dual 30 [(1,p 0xa94838a418420a),(2,p 0x54a41c420c),(2,p 0x5210)] [])
theorem t226625_ok : checkTreeNode 11 72 16 [1,5,8,10,12,4,3,0,2,9] [15] [] t226625 = true := by
  decide +kernel
def t222130 : CertTree := (.branch false t226627 [(7,t226628)])
theorem t222130_ok : checkTreeNode 11 72 15 [1,10,12,5,9,4,3,0,2,6] [] [] t222130 = true := by
  dsimp only [t222130, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t226627_ok,t226628_ok]
  decide +kernel
def t222129 : CertTree := (.conflictDup 3 6 7 10)
theorem t222129_ok : checkTreeNode 11 72 15 [1,5,12,11,9,4,3,14,2,8] [] [] t222129 = true := by
  decide +kernel
def t222128 : CertTree := (.dual 30 [(1,p 0xa94838a418420a),(2,p 0x54a41c420c),(2,p 0x5210)] [])
theorem t222128_ok : checkTreeNode 11 72 15 [1,5,12,11,9,4,3,0,2,8] [14] [] t222128 = true := by
  decide +kernel
def t222127 : CertTree := (.branch false t226625 [(7,t226626)])
theorem t222127_ok : checkTreeNode 11 72 15 [1,5,8,10,12,4,3,0,2,9] [] [] t222127 = true := by
  dsimp only [t222127, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t226625_ok,t226626_ok]
  decide +kernel
def t211675 : CertTree := (.advance 3 5 t222130)
theorem t211675_ok : checkTreeNode 11 72 14 [1,10,12,5,9,4,3,0,2,6] [] [] t211675 = true := by
  dsimp only [t211675, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t222130_ok]
  decide +kernel
def t211674 : CertTree := (.conflictDup 1 3 7 10)
theorem t211674_ok : checkTreeNode 11 72 14 [1,9,12,5,11,4,3,13,2,6] [] [] t211674 = true := by
  decide +kernel
def t211673 : CertTree := (.dual 30 [(1,p 0xa94838a418420a),(2,p 0x54a41c420c),(2,p 0x5210)] [])
theorem t211673_ok : checkTreeNode 11 72 14 [1,9,12,5,11,4,3,0,2,6] [13] [] t211673 = true := by
  decide +kernel
def t211672 : CertTree := (.branch false t222128 [(7,t222129)])
theorem t211672_ok : checkTreeNode 11 72 14 [1,5,12,11,9,4,3,0,2,8] [] [] t211672 = true := by
  dsimp only [t211672, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t222128_ok,t222129_ok]
  decide +kernel
def t211671 : CertTree := (.conflictDup 3 5 7 10)
theorem t211671_ok : checkTreeNode 11 72 14 [1,5,9,11,12,4,3,13,2,8] [] [] t211671 = true := by
  decide +kernel
def t211670 : CertTree := (.dual 30 [(1,p 0xa94838a418420a),(2,p 0x54a41c420c),(2,p 0x5210)] [])
theorem t211670_ok : checkTreeNode 11 72 14 [1,5,9,11,12,4,3,0,2,8] [13] [] t211670 = true := by
  decide +kernel
def t211669 : CertTree := (.conflictDup 4 7 7 9)
theorem t211669_ok : checkTreeNode 11 72 14 [1,5,0,10,8,4,3,13,2,9] [] [] t211669 = true := by
  decide +kernel
def t211668 : CertTree := (.conflictDup 1 3 3 5)
theorem t211668_ok : checkTreeNode 11 72 14 [1,5,13,10,8,4,3,0,2,9] [] [] t211668 = true := by
  decide +kernel
def t211667 : CertTree := (.dual 30 [(1,p 0xa94838a418420a34518828c2),(2,p 0x54a41c420c2c418820c2),(2,p 0x52101c318818c2)] [])
theorem t211667_ok : checkTreeNode 11 72 14 [1,5,0,10,8,4,3,0,2,9] [13] [] t211667 = true := by
  decide +kernel
def t211666 : CertTree := (.advance 0 3 t222127)
theorem t211666_ok : checkTreeNode 11 72 14 [1,5,8,10,12,4,3,0,2,9] [] [] t211666 = true := by
  dsimp only [t211666, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t222127_ok]
  decide +kernel
def t191086 : CertTree := (.conflictDup 3 5 7 9)
theorem t191086_ok : checkTreeNode 11 72 13 [1,10,0,5,9,4,3,12,2,6] [] [] t191086 = true := by
  decide +kernel
def t191085 : CertTree := (.advance 4 6 t211675)
theorem t191085_ok : checkTreeNode 11 72 13 [1,10,12,5,9,4,3,0,2,6] [] [] t191085 = true := by
  dsimp only [t191085, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t211675_ok]
  decide +kernel
def t191084 : CertTree := (.dual 30 [(1,p 0xa94838a418420a34518828c2),(2,p 0x54a41c420c2c418820c2),(2,p 0x52101c318818c2)] [])
theorem t191084_ok : checkTreeNode 11 72 13 [1,10,0,5,9,4,3,0,2,6] [12] [] t191084 = true := by
  decide +kernel
def t191083 : CertTree := (.conflictDup 0 3 7 10)
theorem t191083_ok : checkTreeNode 11 72 13 [1,10,9,5,0,4,3,12,2,6] [] [] t191083 = true := by
  decide +kernel
def t191082 : CertTree := (.conflictDup 1 3 4 7)
theorem t191082_ok : checkTreeNode 11 72 13 [1,10,9,5,12,4,3,0,2,6] [] [] t191082 = true := by
  decide +kernel
def t191081 : CertTree := (.dual 30 [(1,p 0x1529071483111ca40c51852882942),(2,p 0x54a41c420c3c62902946),(2,p 0x29081a2948),(1,p 0x294a)] [])
theorem t191081_ok : checkTreeNode 11 72 13 [1,10,9,5,0,4,3,0,2,6] [12] [] t191081 = true := by
  decide +kernel
def t191080 : CertTree := (.conflictDup 3 6 7 10)
theorem t191080_ok : checkTreeNode 11 72 13 [1,9,0,5,11,4,3,12,2,6] [] [] t191080 = true := by
  decide +kernel
def t191079 : CertTree := (.branch false t211673 [(7,t211674)])
theorem t191079_ok : checkTreeNode 11 72 13 [1,9,12,5,11,4,3,0,2,6] [] [] t191079 = true := by
  dsimp only [t191079, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t211673_ok,t211674_ok]
  decide +kernel
def t191078 : CertTree := (.dual 30 [(1,p 0xa94838a418420a34518828c2),(2,p 0x54a41c420c2c418820c2),(2,p 0x52101c318818c2)] [])
theorem t191078_ok : checkTreeNode 11 72 13 [1,9,0,5,11,4,3,0,2,6] [12] [] t191078 = true := by
  decide +kernel
def t191077 : CertTree := (.conflictDup 1 3 7 10)
theorem t191077_ok : checkTreeNode 11 72 13 [1,9,11,5,0,4,3,12,2,6] [] [] t191077 = true := by
  decide +kernel
def t191076 : CertTree := (.conflictDup 2 4 4 6)
theorem t191076_ok : checkTreeNode 11 72 13 [1,9,11,5,12,4,3,0,2,6] [] [] t191076 = true := by
  decide +kernel
def t191075 : CertTree := (.dual 9 [(1,p 0x54a41c520c3c72902946)] [])
theorem t191075_ok : checkTreeNode 11 72 13 [1,9,11,5,0,4,3,0,2,6] [12] [] t191075 = true := by
  decide +kernel
def t191074 : CertTree := (.conflictDup 2 4 7 9)
theorem t191074_ok : checkTreeNode 11 72 13 [1,10,5,9,0,4,3,12,2,6] [] [] t191074 = true := by
  decide +kernel
def t191073 : CertTree := (.conflictDup 0 3 4 6)
theorem t191073_ok : checkTreeNode 11 72 13 [1,10,5,9,12,4,3,0,2,6] [] [] t191073 = true := by
  decide +kernel
def t191072 : CertTree := (.dual 30 [(1,p 0x1529071483111ca40c51852882942),(2,p 0x54a41c420c3c62902946),(2,p 0x29081a2948),(1,p 0x294a)] [])
theorem t191072_ok : checkTreeNode 11 72 13 [1,10,5,9,0,4,3,0,2,6] [12] [] t191072 = true := by
  decide +kernel
def t191071 : CertTree := (.conflictDup 1 3 7 9)
theorem t191071_ok : checkTreeNode 11 72 13 [1,9,5,11,0,4,3,12,2,6] [] [] t191071 = true := by
  decide +kernel
def t191070 : CertTree := (.conflictDup 2 4 4 6)
theorem t191070_ok : checkTreeNode 11 72 13 [1,9,5,11,12,4,3,0,2,6] [] [] t191070 = true := by
  decide +kernel
def t191069 : CertTree := (.dual 30 [(1,p 0x1529071483111ca40c51852882942),(2,p 0x54a41c420c3c62902946),(2,p 0x29081a2948),(1,p 0x294a)] [])
theorem t191069_ok : checkTreeNode 11 72 13 [1,9,5,11,0,4,3,0,2,6] [12] [] t191069 = true := by
  decide +kernel
def t191068 : CertTree := (.dual 30 [(1,p 0x34518828c2),(2,p 0x2c418820c2),(2,p 0x1c318818c2)] [])
theorem t191068_ok : checkTreeNode 11 72 13 [1,5,0,11,9,4,3,12,2,8] [] [] t191068 = true := by
  decide +kernel
def t191067 : CertTree := (.advance 4 6 t211672)
theorem t191067_ok : checkTreeNode 11 72 13 [1,5,12,11,9,4,3,0,2,8] [] [] t191067 = true := by
  dsimp only [t191067, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t211672_ok]
  decide +kernel
def t191066 : CertTree := (.dual 30 [(1,p 0xa94838a418420a34518828c2),(2,p 0x54a41c420c2c418820c2),(2,p 0x52101c318818c2)] [])
theorem t191066_ok : checkTreeNode 11 72 13 [1,5,0,11,9,4,3,0,2,8] [12] [] t191066 = true := by
  decide +kernel
def t191065 : CertTree := (.conflictDup 4 6 6 8)
theorem t191065_ok : checkTreeNode 11 72 13 [1,5,0,9,11,4,3,12,2,8] [] [] t191065 = true := by
  decide +kernel
def t191064 : CertTree := (.conflictDup 0 3 4 7)
theorem t191064_ok : checkTreeNode 11 72 13 [1,5,12,9,11,4,3,0,2,8] [] [] t191064 = true := by
  decide +kernel
def t191063 : CertTree := (.dual 30 [(1,p 0xa94838a418420a34518828c2),(2,p 0x54a41c420c2c418820c2),(2,p 0x52101c318818c2)] [])
theorem t191063_ok : checkTreeNode 11 72 13 [1,5,0,9,11,4,3,0,2,8] [12] [] t191063 = true := by
  decide +kernel
def t191062 : CertTree := (.conflictDup 1 4 6 10)
theorem t191062_ok : checkTreeNode 11 72 13 [1,5,11,9,0,4,3,12,2,8] [] [] t191062 = true := by
  decide +kernel
def t191061 : CertTree := (.conflictDup 1 3 4 6)
theorem t191061_ok : checkTreeNode 11 72 13 [1,5,11,9,12,4,3,0,2,8] [] [] t191061 = true := by
  decide +kernel
def t191060 : CertTree := (.dual 30 [(1,p 0x1529071483111ca40c51852882942),(2,p 0x54a41c420c3c62902946),(2,p 0x29081a2948),(1,p 0x294a)] [])
theorem t191060_ok : checkTreeNode 11 72 13 [1,5,11,9,0,4,3,0,2,8] [12] [] t191060 = true := by
  decide +kernel
def t191059 : CertTree := (.conflictDup 1 3 7 9)
theorem t191059_ok : checkTreeNode 11 72 13 [1,5,9,11,0,4,3,12,2,8] [] [] t191059 = true := by
  decide +kernel
def t191058 : CertTree := (.branch false t211670 [(7,t211671)])
theorem t191058_ok : checkTreeNode 11 72 13 [1,5,9,11,12,4,3,0,2,8] [] [] t191058 = true := by
  dsimp only [t191058, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t211670_ok,t211671_ok]
  decide +kernel
def t191057 : CertTree := (.dual 30 [(1,p 0x1529071483111ca40c51852882942),(2,p 0x54a41c420c3c62902946),(2,p 0x29081a2948),(1,p 0x294a)] [])
theorem t191057_ok : checkTreeNode 11 72 13 [1,5,9,11,0,4,3,0,2,8] [12] [] t191057 = true := by
  decide +kernel
def t191056 : CertTree := (.branch false t211667 [(2,t211668),(7,t211669)])
theorem t191056_ok : checkTreeNode 11 72 13 [1,5,0,10,8,4,3,0,2,9] [] [] t191056 = true := by
  dsimp only [t191056, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t211667_ok,t211668_ok,t211669_ok]
  decide +kernel
def t191055 : CertTree := (.conflictDup 4 6 7 9)
theorem t191055_ok : checkTreeNode 11 72 13 [1,5,0,8,10,4,3,12,2,9] [] [] t191055 = true := by
  decide +kernel
def t191054 : CertTree := (.conflictDup 1 3 4 7)
theorem t191054_ok : checkTreeNode 11 72 13 [1,5,12,8,10,4,3,0,2,9] [] [] t191054 = true := by
  decide +kernel
def t191053 : CertTree := (.dual 30 [(1,p 0xa94838a418420a34518828c2),(2,p 0x54a41c420c2c418820c2),(2,p 0x52101c318818c2)] [])
theorem t191053_ok : checkTreeNode 11 72 13 [1,5,0,8,10,4,3,0,2,9] [12] [] t191053 = true := by
  decide +kernel
def t191052 : CertTree := (.conflictDup 1 4 7 10)
theorem t191052_ok : checkTreeNode 11 72 13 [1,5,10,8,0,4,3,12,2,9] [] [] t191052 = true := by
  decide +kernel
def t191051 : CertTree := (.conflictDup 0 3 4 6)
theorem t191051_ok : checkTreeNode 11 72 13 [1,5,10,8,12,4,3,0,2,9] [] [] t191051 = true := by
  decide +kernel
def t191050 : CertTree := (.dual 30 [(1,p 0x1529071483111ca40c51852882942),(2,p 0x54a41c420c3c62902946),(2,p 0x29081a2948),(1,p 0x294a)] [])
theorem t191050_ok : checkTreeNode 11 72 13 [1,5,10,8,0,4,3,0,2,9] [12] [] t191050 = true := by
  decide +kernel
def t191049 : CertTree := (.conflictDup 1 4 7 10)
theorem t191049_ok : checkTreeNode 11 72 13 [1,5,8,10,0,4,3,12,2,9] [] [] t191049 = true := by
  decide +kernel
def t191048 : CertTree := (.advance 1 3 t211666)
theorem t191048_ok : checkTreeNode 11 72 13 [1,5,8,10,12,4,3,0,2,9] [] [] t191048 = true := by
  dsimp only [t191048, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t211666_ok]
  decide +kernel
def t191047 : CertTree := (.dual 30 [(1,p 0x1529071483111ca40c51852882942),(2,p 0x54a41c420c3c62902946),(2,p 0x29081a2948),(1,p 0x294a)] [])
theorem t191047_ok : checkTreeNode 11 72 13 [1,5,8,10,0,4,3,0,2,9] [12] [] t191047 = true := by
  decide +kernel
def t161463 : CertTree := (.branch false t191084 [(2,t191085),(7,t191086)])
theorem t161463_ok : checkTreeNode 11 72 12 [1,10,0,5,9,4,3,0,2,6] [] [] t161463 = true := by
  dsimp only [t161463, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t191084_ok,t191085_ok,t191086_ok]
  decide +kernel
def t161462 : CertTree := (.branch false t191081 [(4,t191082),(7,t191083)])
theorem t161462_ok : checkTreeNode 11 72 12 [1,10,9,5,0,4,3,0,2,6] [] [] t161462 = true := by
  dsimp only [t161462, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t191081_ok,t191082_ok,t191083_ok]
  decide +kernel
def t161461 : CertTree := (.dual 4 [(1,p 0x1e294824318818c2)] [])
theorem t161461_ok : checkTreeNode 11 72 12 [1,9,0,5,0,4,3,11,2,6] [] [] t161461 = true := by
  decide +kernel
def t161460 : CertTree := (.branch false t191078 [(2,t191079),(7,t191080)])
theorem t161460_ok : checkTreeNode 11 72 12 [1,9,0,5,11,4,3,0,2,6] [] [] t161460 = true := by
  dsimp only [t161460, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t191078_ok,t191079_ok,t191080_ok]
  decide +kernel
def t161459 : CertTree := (.branch false t191075 [(4,t191076),(7,t191077)])
theorem t161459_ok : checkTreeNode 11 72 12 [1,9,11,5,0,4,3,0,2,6] [] [] t161459 = true := by
  dsimp only [t161459, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t191075_ok,t191076_ok,t191077_ok]
  decide +kernel
def t161458 : CertTree := (.dual 10003 [(1429,p 0x2a520e21061e394824418820c2),(1428,p 0x529418c6)] [])
theorem t161458_ok : checkTreeNode 11 72 12 [1,9,0,5,0,4,3,0,2,6] [11] [] t161458 = true := by
  decide +kernel
def t161457 : CertTree := (.conflictDup 3 5 7 10)
theorem t161457_ok : checkTreeNode 11 72 12 [1,0,5,10,9,4,3,11,2,6] [] [] t161457 = true := by
  decide +kernel
def t161456 : CertTree := (.conflictDup 1 3 4 7)
theorem t161456_ok : checkTreeNode 11 72 12 [1,11,5,10,9,4,3,0,2,6] [] [] t161456 = true := by
  decide +kernel
def t161455 : CertTree := (.dual 30 [(1,p 0x54a41c520c2105162882),(2,p 0x2a520e2106122082),(2,p 0x29080e1882),(1,p 0xa1082)] [])
theorem t161455_ok : checkTreeNode 11 72 12 [1,0,5,10,9,4,3,0,2,6] [11] [] t161455 = true := by
  decide +kernel
def t161454 : CertTree := (.branch false t191072 [(4,t191073),(7,t191074)])
theorem t161454_ok : checkTreeNode 11 72 12 [1,10,5,9,0,4,3,0,2,6] [] [] t161454 = true := by
  dsimp only [t161454, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t191072_ok,t191073_ok,t191074_ok]
  decide +kernel
def t161453 : CertTree := (.conflictDup 1 3 6 8)
theorem t161453_ok : checkTreeNode 11 72 12 [1,9,5,0,0,4,3,11,2,6] [] [] t161453 = true := by
  decide +kernel
def t161452 : CertTree := (.conflictDup 0 3 4 6)
theorem t161452_ok : checkTreeNode 11 72 12 [1,9,5,0,11,4,3,0,2,6] [] [] t161452 = true := by
  decide +kernel
def t161451 : CertTree := (.branch false t191069 [(4,t191070),(7,t191071)])
theorem t161451_ok : checkTreeNode 11 72 12 [1,9,5,11,0,4,3,0,2,6] [] [] t161451 = true := by
  dsimp only [t161451, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t191069_ok,t191070_ok,t191071_ok]
  decide +kernel
def t161450 : CertTree := (.dual 10 [(1,p 0x2a520e29062278c41842082102),(1,p 0x162108)] [])
theorem t161450_ok : checkTreeNode 11 72 12 [1,9,5,0,0,4,3,0,2,6] [11] [] t161450 = true := by
  decide +kernel
def t161449 : CertTree := (.conflictDup 4 6 7 9)
theorem t161449_ok : checkTreeNode 11 72 12 [1,5,0,0,9,4,3,11,2,8] [] [] t161449 = true := by
  decide +kernel
def t161448 : CertTree := (.branch false t191066 [(2,t191067),(7,t191068)])
theorem t161448_ok : checkTreeNode 11 72 12 [1,5,0,11,9,4,3,0,2,8] [] [] t161448 = true := by
  dsimp only [t161448, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t191066_ok,t191067_ok,t191068_ok]
  decide +kernel
def t161447 : CertTree := (.conflictDup 1 3 4 7)
theorem t161447_ok : checkTreeNode 11 72 12 [1,5,11,0,9,4,3,0,2,8] [] [] t161447 = true := by
  decide +kernel
def t161446 : CertTree := (.dual 30 [(1,p 0x2a520e290610828f34518828c2),(2,p 0x15290710830d2c418820c2),(2,p 0x14840b1c318818c2),(1,p 0x2108)] [])
theorem t161446_ok : checkTreeNode 11 72 12 [1,5,0,0,9,4,3,0,2,8] [11] [] t161446 = true := by
  decide +kernel
def t161445 : CertTree := (.dual 4 [(1,p 0x1e294824318818c2)] [])
theorem t161445_ok : checkTreeNode 11 72 12 [1,5,0,9,0,4,3,11,2,8] [] [] t161445 = true := by
  decide +kernel
def t161444 : CertTree := (.branch false t191063 [(2,t191064),(7,t191065)])
theorem t161444_ok : checkTreeNode 11 72 12 [1,5,0,9,11,4,3,0,2,8] [] [] t161444 = true := by
  dsimp only [t161444, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t191063_ok,t191064_ok,t191065_ok]
  decide +kernel
def t161443 : CertTree := (.branch false t191060 [(4,t191061),(7,t191062)])
theorem t161443_ok : checkTreeNode 11 72 12 [1,5,11,9,0,4,3,0,2,8] [] [] t161443 = true := by
  dsimp only [t161443, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t191060_ok,t191061_ok,t191062_ok]
  decide +kernel
def t161442 : CertTree := (.dual 30 [(1,p 0x2a520e290622394834518828c2),(2,p 0x2a520e21061e31482c418820c2),(2,p 0x29081a29481c318818c2),(1,p 0x294a)] [])
theorem t161442_ok : checkTreeNode 11 72 12 [1,5,0,9,0,4,3,0,2,8] [11] [] t161442 = true := by
  decide +kernel
def t161441 : CertTree := (.conflictDup 1 3 6 8)
theorem t161441_ok : checkTreeNode 11 72 12 [1,5,9,0,0,4,3,11,2,8] [] [] t161441 = true := by
  decide +kernel
def t161440 : CertTree := (.conflictDup 0 3 4 6)
theorem t161440_ok : checkTreeNode 11 72 12 [1,5,9,0,11,4,3,0,2,8] [] [] t161440 = true := by
  decide +kernel
def t161439 : CertTree := (.branch false t191057 [(4,t191058),(7,t191059)])
theorem t161439_ok : checkTreeNode 11 72 12 [1,5,9,11,0,4,3,0,2,8] [] [] t161439 = true := by
  dsimp only [t161439, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t191057_ok,t191058_ok,t191059_ok]
  decide +kernel
def t161438 : CertTree := (.dual 30 [(1,p 0x2a520e29062278c41852082902),(2,p 0x2a520e21061e68a41842082102),(2,p 0x29081a2908),(1,p 0x162108)] [])
theorem t161438_ok : checkTreeNode 11 72 12 [1,5,9,0,0,4,3,0,2,8] [11] [] t161438 = true := by
  decide +kernel
def t161437 : CertTree := (.advance 4 6 t191056)
theorem t161437_ok : checkTreeNode 11 72 12 [1,5,0,10,8,4,3,0,2,9] [] [] t161437 = true := by
  dsimp only [t161437, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t191056_ok]
  decide +kernel
def t161436 : CertTree := (.branch false t191053 [(2,t191054),(7,t191055)])
theorem t161436_ok : checkTreeNode 11 72 12 [1,5,0,8,10,4,3,0,2,9] [] [] t161436 = true := by
  dsimp only [t161436, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t191053_ok,t191054_ok,t191055_ok]
  decide +kernel
def t161435 : CertTree := (.branch false t191050 [(4,t191051),(7,t191052)])
theorem t161435_ok : checkTreeNode 11 72 12 [1,5,10,8,0,4,3,0,2,9] [] [] t161435 = true := by
  dsimp only [t161435, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t191050_ok,t191051_ok,t191052_ok]
  decide +kernel
def t161434 : CertTree := (.branch false t191047 [(4,t191048),(7,t191049)])
theorem t161434_ok : checkTreeNode 11 72 12 [1,5,8,10,0,4,3,0,2,9] [] [] t161434 = true := by
  dsimp only [t161434, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t191047_ok,t191048_ok,t191049_ok]
  decide +kernel
def t125105 : CertTree := (.conflictDup 3 6 7 10)
theorem t125105_ok : checkTreeNode 11 72 11 [1,0,0,5,9,4,3,10,2,6] [] [] t125105 = true := by
  decide +kernel
def t125104 : CertTree := (.dual 10 [(1,p 0x54a41c520c2105162882)] [])
theorem t125104_ok : checkTreeNode 11 72 11 [1,0,10,5,9,4,3,0,2,6] [] [] t125104 = true := by
  decide +kernel
def t125103 : CertTree := (.advance 0 2 t161463)
theorem t125103_ok : checkTreeNode 11 72 11 [1,10,0,5,9,4,3,0,2,6] [] [] t125103 = true := by
  dsimp only [t125103, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t161463_ok]
  decide +kernel
def t125102 : CertTree := (.dual 30 [(1,p 0x1529071483084146962882),(2,p 0xa9483884185922082),(2,p 0xa42038e1882),(1,p 0xa1082)] [])
theorem t125102_ok : checkTreeNode 11 72 11 [1,0,0,5,9,4,3,0,2,6] [10] [] t125102 = true := by
  decide +kernel
def t125101 : CertTree := (.dual 30 [(1,p 0x22394818a3162882),(2,p 0x1e314814a3122082),(2,p 0xd14a40e1882),(1,p 0x14a50a1082)] [])
theorem t125101_ok : checkTreeNode 11 72 11 [1,0,9,5,0,4,3,10,2,6] [] [] t125101 = true := by
  decide +kernel
def t125100 : CertTree := (.conflictDup 2 4 4 6)
theorem t125100_ok : checkTreeNode 11 72 11 [1,0,9,5,10,4,3,0,2,6] [] [] t125100 = true := by
  decide +kernel
def t125099 : CertTree := (.advance 0 2 t161462)
theorem t125099_ok : checkTreeNode 11 72 11 [1,10,9,5,0,4,3,0,2,6] [] [] t125099 = true := by
  dsimp only [t125099, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t161462_ok]
  decide +kernel
def t125098 : CertTree := (.dual 30 [(1,p 0x2a520e290622394818a3162882),(2,p 0x2a520e21061e314814a3122082),(2,p 0x14840d14a40e1882),(1,p 0x14a50a1082)] [])
theorem t125098_ok : checkTreeNode 11 72 11 [1,0,9,5,0,4,3,0,2,6] [10] [] t125098 = true := by
  decide +kernel
def t125097 : CertTree := (.branch false t161458 [(2,t161459),(4,t161460),(7,t161461)])
theorem t125097_ok : checkTreeNode 11 72 11 [1,9,0,5,0,4,3,0,2,6] [] [] t125097 = true := by
  dsimp only [t125097, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t161458_ok,t161459_ok,t161460_ok,t161461_ok]
  decide +kernel
def t125096 : CertTree := (.conflictDup 4 6 6 8)
theorem t125096_ok : checkTreeNode 11 72 11 [1,0,5,0,9,4,3,10,2,6] [] [] t125096 = true := by
  decide +kernel
def t125095 : CertTree := (.branch false t161455 [(1,t161456),(7,t161457)])
theorem t125095_ok : checkTreeNode 11 72 11 [1,0,5,10,9,4,3,0,2,6] [] [] t125095 = true := by
  dsimp only [t125095, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t161455_ok,t161456_ok,t161457_ok]
  decide +kernel
def t125094 : CertTree := (.conflictDup 0 3 4 7)
theorem t125094_ok : checkTreeNode 11 72 11 [1,10,5,0,9,4,3,0,2,6] [] [] t125094 = true := by
  decide +kernel
def t125093 : CertTree := (.dual 30 [(1,p 0x2a520e290610828f1883162882),(2,p 0x15290710830d1483122082),(2,p 0x521014840e1882),(1,p 0x10840a1082)] [])
theorem t125093_ok : checkTreeNode 11 72 11 [1,0,5,0,9,4,3,0,2,6] [10] [] t125093 = true := by
  decide +kernel
def t125092 : CertTree := (.dual 30 [(1,p 0x22394818a3162882),(2,p 0x1e314814a3122082),(2,p 0xd14a40e1882),(1,p 0x14a50a1082)] [])
theorem t125092_ok : checkTreeNode 11 72 11 [1,0,5,9,0,4,3,10,2,6] [] [] t125092 = true := by
  decide +kernel
def t125091 : CertTree := (.conflictDup 2 4 4 6)
theorem t125091_ok : checkTreeNode 11 72 11 [1,0,5,9,10,4,3,0,2,6] [] [] t125091 = true := by
  decide +kernel
def t125090 : CertTree := (.advance 0 2 t161454)
theorem t125090_ok : checkTreeNode 11 72 11 [1,10,5,9,0,4,3,0,2,6] [] [] t125090 = true := by
  dsimp only [t125090, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t161454_ok]
  decide +kernel
def t125089 : CertTree := (.dual 30 [(1,p 0x2a520e290622394818a3162882),(2,p 0x2a520e21061e314814a3122082),(2,p 0x14840d14a40e1882),(1,p 0x14a50a1082)] [])
theorem t125089_ok : checkTreeNode 11 72 11 [1,0,5,9,0,4,3,0,2,6] [10] [] t125089 = true := by
  decide +kernel
def t125088 : CertTree := (.branch false t161450 [(3,t161451),(4,t161452),(7,t161453)])
theorem t125088_ok : checkTreeNode 11 72 11 [1,9,5,0,0,4,3,0,2,6] [] [] t125088 = true := by
  dsimp only [t125088, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t161450_ok,t161451_ok,t161452_ok,t161453_ok]
  decide +kernel
def t125087 : CertTree := (.branch false t161446 [(2,t161447),(3,t161448),(7,t161449)])
theorem t125087_ok : checkTreeNode 11 72 11 [1,5,0,0,9,4,3,0,2,8] [] [] t125087 = true := by
  dsimp only [t125087, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t161446_ok,t161447_ok,t161448_ok,t161449_ok]
  decide +kernel
def t125086 : CertTree := (.branch false t161442 [(2,t161443),(4,t161444),(7,t161445)])
theorem t125086_ok : checkTreeNode 11 72 11 [1,5,0,9,0,4,3,0,2,8] [] [] t125086 = true := by
  dsimp only [t125086, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t161442_ok,t161443_ok,t161444_ok,t161445_ok]
  decide +kernel
def t125085 : CertTree := (.branch false t161438 [(3,t161439),(4,t161440),(7,t161441)])
theorem t125085_ok : checkTreeNode 11 72 11 [1,5,9,0,0,4,3,0,2,8] [] [] t125085 = true := by
  dsimp only [t125085, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t161438_ok,t161439_ok,t161440_ok,t161441_ok]
  decide +kernel
def t125084 : CertTree := (.conflictDup 4 6 7 9)
theorem t125084_ok : checkTreeNode 11 72 11 [1,5,0,0,8,4,3,10,2,9] [] [] t125084 = true := by
  decide +kernel
def t125083 : CertTree := (.advance 8 10 t161437)
theorem t125083_ok : checkTreeNode 11 72 11 [1,5,0,10,8,4,3,0,2,9] [] [] t125083 = true := by
  dsimp only [t125083, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t161437_ok]
  decide +kernel
def t125082 : CertTree := (.conflictDup 1 3 4 7)
theorem t125082_ok : checkTreeNode 11 72 11 [1,5,10,0,8,4,3,0,2,9] [] [] t125082 = true := by
  decide +kernel
def t125081 : CertTree := (.dual 30 [(1,p 0x2a520e290610828f34518828c2),(2,p 0x15290710830d2c418820c2),(2,p 0x14840b1c318818c2),(1,p 0x2108)] [])
theorem t125081_ok : checkTreeNode 11 72 11 [1,5,0,0,8,4,3,0,2,9] [10] [] t125081 = true := by
  decide +kernel
def t125080 : CertTree := (.dual 30 [(1,p 0x22394834518828c2),(2,p 0x1e31482c418820c2),(2,p 0x1a29481c318818c2),(1,p 0x294a)] [])
theorem t125080_ok : checkTreeNode 11 72 11 [1,5,0,8,0,4,3,10,2,9] [] [] t125080 = true := by
  decide +kernel
def t125079 : CertTree := (.advance 8 10 t161436)
theorem t125079_ok : checkTreeNode 11 72 11 [1,5,0,8,10,4,3,0,2,9] [] [] t125079 = true := by
  dsimp only [t125079, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t161436_ok]
  decide +kernel
def t125078 : CertTree := (.advance 8 10 t161435)
theorem t125078_ok : checkTreeNode 11 72 11 [1,5,10,8,0,4,3,0,2,9] [] [] t125078 = true := by
  dsimp only [t125078, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t161435_ok]
  decide +kernel
def t125077 : CertTree := (.dual 30 [(1,p 0x2a520e290622394834518828c2),(2,p 0x2a520e21061e31482c418820c2),(2,p 0x29081a29481c318818c2),(1,p 0x294a)] [])
theorem t125077_ok : checkTreeNode 11 72 11 [1,5,0,8,0,4,3,0,2,9] [10] [] t125077 = true := by
  decide +kernel
def t125076 : CertTree := (.conflictDup 1 3 6 8)
theorem t125076_ok : checkTreeNode 11 72 11 [1,5,8,0,0,4,3,10,2,9] [] [] t125076 = true := by
  decide +kernel
def t125075 : CertTree := (.conflictDup 0 3 4 6)
theorem t125075_ok : checkTreeNode 11 72 11 [1,5,8,0,10,4,3,0,2,9] [] [] t125075 = true := by
  decide +kernel
def t125074 : CertTree := (.advance 8 10 t161434)
theorem t125074_ok : checkTreeNode 11 72 11 [1,5,8,10,0,4,3,0,2,9] [] [] t125074 = true := by
  dsimp only [t125074, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t161434_ok]
  decide +kernel
def t125073 : CertTree := (.dual 30 [(1,p 0x2a520e29062278c41852082902),(2,p 0x2a520e21061e68a41842082102),(2,p 0x29081a2908),(1,p 0x162108)] [])
theorem t125073_ok : checkTreeNode 11 72 11 [1,5,8,0,0,4,3,0,2,9] [10] [] t125073 = true := by
  decide +kernel
def t86202 : CertTree := (.dual 30 [(1,p 0x4472906962882),(2,p 0x3c62905922082),(2,p 0x34529038e1882),(1,p 0x14a50a1082)] [])
theorem t86202_ok : checkTreeNode 11 72 10 [1,0,0,5,0,4,3,9,2,6] [] [] t86202 = true := by
  decide +kernel
def t86201 : CertTree := (.branch false t125102 [(1,t125103),(2,t125104),(7,t125105)])
theorem t86201_ok : checkTreeNode 11 72 10 [1,0,0,5,9,4,3,0,2,6] [] [] t86201 = true := by
  dsimp only [t86201, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t125102_ok,t125103_ok,t125104_ok,t125105_ok]
  decide +kernel
def t86200 : CertTree := (.branch false t125098 [(1,t125099),(4,t125100),(7,t125101)])
theorem t86200_ok : checkTreeNode 11 72 10 [1,0,9,5,0,4,3,0,2,6] [] [] t86200 = true := by
  dsimp only [t86200, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t125098_ok,t125099_ok,t125100_ok,t125101_ok]
  decide +kernel
def t86199 : CertTree := (.advance 0 2 t125097)
theorem t86199_ok : checkTreeNode 11 72 10 [1,9,0,5,0,4,3,0,2,6] [] [] t86199 = true := by
  dsimp only [t86199, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t125097_ok]
  decide +kernel
def t86198 : CertTree := (.dual 30 [(1,p 0x54a41c520c4472906962882),(2,p 0x54a41c420c3c62905922082),(2,p 0x521034529038e1882),(1,p 0x14a50a1082)] [])
theorem t86198_ok : checkTreeNode 11 72 10 [1,0,0,5,0,4,3,0,2,6] [9] [] t86198 = true := by
  decide +kernel
def t86197 : CertTree := (.dual 30 [(1,p 0x44f1883162882),(2,p 0x3cd1483122082),(2,p 0xd14840e1882),(1,p 0xb10840a1082)] [])
theorem t86197_ok : checkTreeNode 11 72 10 [1,0,5,0,0,4,3,9,2,6] [] [] t86197 = true := by
  decide +kernel
def t86196 : CertTree := (.branch false t125093 [(1,t125094),(3,t125095),(7,t125096)])
theorem t86196_ok : checkTreeNode 11 72 10 [1,0,5,0,9,4,3,0,2,6] [] [] t86196 = true := by
  dsimp only [t86196, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t125093_ok,t125094_ok,t125095_ok,t125096_ok]
  decide +kernel
def t86195 : CertTree := (.branch false t125089 [(1,t125090),(4,t125091),(7,t125092)])
theorem t86195_ok : checkTreeNode 11 72 10 [1,0,5,9,0,4,3,0,2,6] [] [] t86195 = true := by
  dsimp only [t86195, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t125089_ok,t125090_ok,t125091_ok,t125092_ok]
  decide +kernel
def t86194 : CertTree := (.advance 0 2 t125088)
theorem t86194_ok : checkTreeNode 11 72 10 [1,9,5,0,0,4,3,0,2,6] [] [] t86194 = true := by
  dsimp only [t86194, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t125088_ok]
  decide +kernel
def t86193 : CertTree := (.dual 30 [(1,p 0x54a41c520c44f1883162882),(2,p 0x54a41c420c3cd1483122082),(2,p 0x14840d14840e1882),(1,p 0xb10840a1082)] [])
theorem t86193_ok : checkTreeNode 11 72 10 [1,0,5,0,0,4,3,0,2,6] [9] [] t86193 = true := by
  decide +kernel
def t86192 : CertTree := (.dual 30 [(1,p 0x44f34518828c2),(2,p 0x3cd2c418820c2),(2,p 0x34b1c318818c2),(1,p 0x162108)] [])
theorem t86192_ok : checkTreeNode 11 72 10 [1,5,0,0,0,4,3,9,2,8] [] [] t86192 = true := by
  decide +kernel
def t86191 : CertTree := (.advance 8 10 t125087)
theorem t86191_ok : checkTreeNode 11 72 10 [1,5,0,0,9,4,3,0,2,8] [] [] t86191 = true := by
  dsimp only [t86191, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t125087_ok]
  decide +kernel
def t86190 : CertTree := (.advance 8 10 t125086)
theorem t86190_ok : checkTreeNode 11 72 10 [1,5,0,9,0,4,3,0,2,8] [] [] t86190 = true := by
  dsimp only [t86190, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t125086_ok]
  decide +kernel
def t86189 : CertTree := (.advance 8 10 t125085)
theorem t86189_ok : checkTreeNode 11 72 10 [1,5,9,0,0,4,3,0,2,8] [] [] t86189 = true := by
  dsimp only [t86189, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t125085_ok]
  decide +kernel
def t86188 : CertTree := (.dual 30 [(1,p 0x54a41c520c44f34518828c2),(2,p 0x54a41c420c3cd2c418820c2),(2,p 0x521034b1c318818c2),(1,p 0x162108)] [])
theorem t86188_ok : checkTreeNode 11 72 10 [1,5,0,0,0,4,3,0,2,8] [9] [] t86188 = true := by
  decide +kernel
def t86187 : CertTree := (.branch false t125081 [(2,t125082),(3,t125083),(7,t125084)])
theorem t86187_ok : checkTreeNode 11 72 10 [1,5,0,0,8,4,3,0,2,9] [] [] t86187 = true := by
  dsimp only [t86187, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t125081_ok,t125082_ok,t125083_ok,t125084_ok]
  decide +kernel
def t86186 : CertTree := (.conflictDup 4 6 6 8)
theorem t86186_ok : checkTreeNode 11 72 10 [1,5,0,0,8,4,3,9,2,0] [] [] t86186 = true := by
  decide +kernel
def t86185 : CertTree := (.dual 10 [(1,p 0x54a524a94838a418420a34518828c2)] [])
theorem t86185_ok : checkTreeNode 11 72 10 [1,5,0,9,8,4,3,0,2,0] [] [] t86185 = true := by
  decide +kernel
def t86184 : CertTree := (.conflictDup 0 3 4 7)
theorem t86184_ok : checkTreeNode 11 72 10 [1,5,9,0,8,4,3,0,2,0] [] [] t86184 = true := by
  decide +kernel
def t86183 : CertTree := (.dual 30 [(1,p 0x1529492a520e290610828f34518828c2),(2,p 0xa94a495290710830d2c418820c2),(2,p 0x15294914840b1c318818c2),(1,p 0x54a5242108),(9,p 0x5294)] [])
theorem t86183_ok : checkTreeNode 11 72 10 [1,5,0,0,8,4,3,0,2,0] [9] [] t86183 = true := by
  decide +kernel
def t86182 : CertTree := (.branch false t125077 [(2,t125078),(4,t125079),(7,t125080)])
theorem t86182_ok : checkTreeNode 11 72 10 [1,5,0,8,0,4,3,0,2,9] [] [] t86182 = true := by
  dsimp only [t86182, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t125077_ok,t125078_ok,t125079_ok,t125080_ok]
  decide +kernel
def t86181 : CertTree := (.dual 30 [(1,p 0xa94a48a520528e294622394834518828c2),(2,p 0x54a524529029471e31482c418820c2),(2,p 0x2a529229481a29481c318818c2),(1,p 0x54a524294a),(9,p 0x5294)] [])
theorem t86181_ok : checkTreeNode 11 72 10 [1,5,0,8,0,4,3,9,2,0] [] [] t86181 = true := by
  decide +kernel
def t86180 : CertTree := (.dual 10 [(1,p 0x54a524a94838a418420a34518828c2)] [])
theorem t86180_ok : checkTreeNode 11 72 10 [1,5,0,8,9,4,3,0,2,0] [] [] t86180 = true := by
  decide +kernel
def t86179 : CertTree := (.dual 7 [(1,p 0x2a529254941c4a0c3c72902946)] [])
theorem t86179_ok : checkTreeNode 11 72 10 [1,5,9,8,0,4,3,0,2,0] [] [] t86179 = true := by
  decide +kernel
def t86178 : CertTree := (.dual 30 [(1,p 0x1529492a520e290622394834518828c2),(2,p 0x1529492a520e21061e31482c418820c2),(2,p 0x2a529229081a29481c318818c2),(1,p 0x54a524294a),(9,p 0x5294)] [])
theorem t86178_ok : checkTreeNode 11 72 10 [1,5,0,8,0,4,3,0,2,0] [9] [] t86178 = true := by
  decide +kernel
def t86177 : CertTree := (.branch false t125073 [(3,t125074),(4,t125075),(7,t125076)])
theorem t86177_ok : checkTreeNode 11 72 10 [1,5,8,0,0,4,3,0,2,9] [] [] t86177 = true := by
  dsimp only [t86177, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t125073_ok,t125074_ok,t125075_ok,t125076_ok]
  decide +kernel
def t86176 : CertTree := (.conflictDup 0 3 6 9)
theorem t86176_ok : checkTreeNode 11 72 10 [1,5,8,0,0,4,3,9,2,0] [] [] t86176 = true := by
  decide +kernel
def t86175 : CertTree := (.conflictDup 1 3 4 6)
theorem t86175_ok : checkTreeNode 11 72 10 [1,5,8,0,9,4,3,0,2,0] [] [] t86175 = true := by
  decide +kernel
def t86174 : CertTree := (.dual 7 [(1,p 0x2a529254941c4a0c3c72902946)] [])
theorem t86174_ok : checkTreeNode 11 72 10 [1,5,8,9,0,4,3,0,2,0] [] [] t86174 = true := by
  decide +kernel
def t86173 : CertTree := (.dual 30 [(1,p 0x1529492a520e29062278c41852082902),(2,p 0x1529492a520e21061e68a41842082102),(2,p 0x2a529229081a2908),(1,p 0x152949162108),(9,p 0x5294)] [])
theorem t86173_ok : checkTreeNode 11 72 10 [1,5,8,0,0,4,3,0,2,0] [9] [] t86173 = true := by
  decide +kernel
def t51776 : CertTree := (.branch false t86198 [(1,t86199),(2,t86200),(4,t86201),(7,t86202)])
theorem t51776_ok : checkTreeNode 11 72 9 [1,0,0,5,0,4,3,0,2,6] [] [] t51776 = true := by
  dsimp only [t51776, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t86198_ok,t86199_ok,t86200_ok,t86201_ok,t86202_ok]
  decide +kernel
def t51775 : CertTree := (.branch false t86193 [(1,t86194),(3,t86195),(4,t86196),(7,t86197)])
theorem t51775_ok : checkTreeNode 11 72 9 [1,0,5,0,0,4,3,0,2,6] [] [] t51775 = true := by
  dsimp only [t51775, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t86193_ok,t86194_ok,t86195_ok,t86196_ok,t86197_ok]
  decide +kernel
def t51774 : CertTree := (.branch false t86188 [(2,t86189),(3,t86190),(4,t86191),(7,t86192)])
theorem t51774_ok : checkTreeNode 11 72 9 [1,5,0,0,0,4,3,0,2,8] [] [] t51774 = true := by
  dsimp only [t51774, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t86188_ok,t86189_ok,t86190_ok,t86191_ok,t86192_ok]
  decide +kernel
def t51773 : CertTree := (.dual 30 [(1,p 0x15294914a40a51c528c44f34518828c2),(2,p 0xa94a48a520528e3cd2c418820c2),(2,p 0x54a524529034b1c318818c2),(1,p 0x152949162108),(9,p 0x5294)] [])
theorem t51773_ok : checkTreeNode 11 72 9 [1,5,0,0,0,4,3,8,2,0] [] [] t51773 = true := by
  decide +kernel
def t51772 : CertTree := (.branch false t86183 [(2,t86184),(3,t86185),(7,t86186),(9,t86187)])
theorem t51772_ok : checkTreeNode 11 72 9 [1,5,0,0,8,4,3,0,2,0] [] [] t51772 = true := by
  dsimp only [t51772, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t86183_ok,t86184_ok,t86185_ok,t86186_ok,t86187_ok]
  decide +kernel
def t51771 : CertTree := (.branch false t86178 [(2,t86179),(4,t86180),(7,t86181),(9,t86182)])
theorem t51771_ok : checkTreeNode 11 72 9 [1,5,0,8,0,4,3,0,2,0] [] [] t51771 = true := by
  dsimp only [t51771, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t86178_ok,t86179_ok,t86180_ok,t86181_ok,t86182_ok]
  decide +kernel
def t51770 : CertTree := (.branch false t86173 [(3,t86174),(4,t86175),(7,t86176),(9,t86177)])
theorem t51770_ok : checkTreeNode 11 72 9 [1,5,8,0,0,4,3,0,2,0] [] [] t51770 = true := by
  dsimp only [t51770, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t86173_ok,t86174_ok,t86175_ok,t86176_ok,t86177_ok]
  decide +kernel
def t51769 : CertTree := (.dual 30 [(1,p 0x2a529254a41c520c44f34518828c2),(2,p 0x2a529254a41c420c3cd2c418820c2),(2,p 0x54a524521034b1c318818c2),(1,p 0x152949162108),(9,p 0x5294)] [])
theorem t51769_ok : checkTreeNode 11 72 9 [1,5,0,0,0,4,3,0,2,0] [8] [] t51769 = true := by
  decide +kernel
def t26561 : CertTree := (.advance 8 10 t51776)
theorem t26561_ok : checkTreeNode 11 72 8 [1,0,0,5,0,4,3,0,2,6] [] [] t26561 = true := by
  dsimp only [t26561, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t51776_ok]
  decide +kernel
def t26560 : CertTree := (.advance 8 10 t51775)
theorem t26560_ok : checkTreeNode 11 72 8 [1,0,5,0,0,4,3,0,2,6] [] [] t26560 = true := by
  dsimp only [t26560, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t51775_ok]
  decide +kernel
def t26559 : CertTree := (.branch false t51769 [(2,t51770),(3,t51771),(4,t51772),(7,t51773),(9,t51774)])
theorem t26559_ok : checkTreeNode 11 72 8 [1,5,0,0,0,4,3,0,2,0] [] [] t26559 = true := by
  dsimp only [t26559, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t51769_ok,t51770_ok,t51771_ok,t51772_ok,t51773_ok,t51774_ok]
  decide +kernel
def t10981 : CertTree := (.advance 5 7 t26561)
theorem t10981_ok : checkTreeNode 11 72 7 [1,0,0,5,0,4,3,0,2,6] [] [] t10981 = true := by
  dsimp only [t10981, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t26561_ok]
  decide +kernel
def t10980 : CertTree := (.dual 30 [(1,p 0x15294914a40a51c528c4472906962882),(2,p 0xa94a48a520528e3c62905922082),(2,p 0x54a524529034529038e1882),(1,p 0x2a529214a50a1082),(9,p 0x5294)] [])
theorem t10980_ok : checkTreeNode 11 72 7 [1,0,0,5,0,4,3,6,2,0] [] [] t10980 = true := by
  decide +kernel
def t10979 : CertTree := (.dual 10006 [(152,p 0x1529492a520e290612828841079e3882),(909,p 0x54a524a94838a4186922082),(454,p 0xa52838a1082),(909,p 0x294a0a1082)] [])
theorem t10979_ok : checkTreeNode 11 72 7 [1,0,0,5,6,4,3,0,2,0] [] [] t10979 = true := by
  decide +kernel
def t10978 : CertTree := (.dual 8 [(1,p 0x1529492a520e25061e394818a3122082),(1,p 0x1529490a1082)] [])
theorem t10978_ok : checkTreeNode 11 72 7 [1,0,6,5,0,4,3,0,2,0] [] [] t10978 = true := by
  decide +kernel
def t10977 : CertTree := (.conflictDup 0 2 5 7)
theorem t10977_ok : checkTreeNode 11 72 7 [1,6,0,5,0,4,3,0,2,0] [] [] t10977 = true := by
  decide +kernel
def t10976 : CertTree := (.dual 30 [(1,p 0x2a529254a41c520c4472906962882),(2,p 0x2a529254a41c420c3c62905922082),(2,p 0x54a524521034529038e1882),(1,p 0x2a529214a50a1082),(9,p 0x5294)] [])
theorem t10976_ok : checkTreeNode 11 72 7 [1,0,0,5,0,4,3,0,2,0] [6] [] t10976 = true := by
  decide +kernel
def t10975 : CertTree := (.advance 5 7 t26560)
theorem t10975_ok : checkTreeNode 11 72 7 [1,0,5,0,0,4,3,0,2,6] [] [] t10975 = true := by
  dsimp only [t10975, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t26560_ok]
  decide +kernel
def t10974 : CertTree := (.dual 30 [(1,p 0x15294914a40a51c528c44f1883162882),(2,p 0xa94a48a520528e3cd1483122082),(2,p 0x15294914a40d14840e1882),(1,p 0xa94a48b10840a1082),(9,p 0x5294)] [])
theorem t10974_ok : checkTreeNode 11 72 7 [1,0,5,0,0,4,3,6,2,0] [] [] t10974 = true := by
  decide +kernel
def t10973 : CertTree := (.dual 9998 [(833,p 0x1529492a520e290614828f1c83162882),(1667,p 0x1529490a1082)] [])
theorem t10973_ok : checkTreeNode 11 72 7 [1,0,5,0,6,4,3,0,2,0] [] [] t10973 = true := by
  decide +kernel
def t10972 : CertTree := (.dual 8 [(1,p 0x1529492a520e25061e394818a3122082),(1,p 0x1529490a1082)] [])
theorem t10972_ok : checkTreeNode 11 72 7 [1,0,5,6,0,4,3,0,2,0] [] [] t10972 = true := by
  decide +kernel
def t10971 : CertTree := (.conflictDup 0 2 5 7)
theorem t10971_ok : checkTreeNode 11 72 7 [1,6,5,0,0,4,3,0,2,0] [] [] t10971 = true := by
  decide +kernel
def t10970 : CertTree := (.dual 30 [(1,p 0x2a529254a41c520c44f1883162882),(2,p 0x2a529254a41c420c3cd1483122082),(2,p 0x15294914840d14840e1882),(1,p 0xa94a48b10840a1082),(9,p 0x5294)] [])
theorem t10970_ok : checkTreeNode 11 72 7 [1,0,5,0,0,4,3,0,2,0] [6] [] t10970 = true := by
  decide +kernel
def t10969 : CertTree := (.advance 5 7 t26559)
theorem t10969_ok : checkTreeNode 11 72 7 [1,5,0,0,0,4,3,0,2,0] [] [] t10969 = true := by
  dsimp only [t10969, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t26559_ok]
  decide +kernel
def t3511 : CertTree := (.conflictDup 5 7 8 10)
theorem t3511_ok : checkTreeNode 11 72 6 [1,0,0,0,0,4,3,0,2,5] [] [] t3511 = true := by
  decide +kernel
def t3510 : CertTree := (.conflictDup 5 7 7 9)
theorem t3510_ok : checkTreeNode 11 72 6 [1,0,0,0,0,4,3,5,2,0] [] [] t3510 = true := by
  decide +kernel
def t3509 : CertTree := (.dual 9998 [(714,p 0x2a529254a41c520c2905267962882),(2143,p 0x54a52438a1082)] [])
theorem t3509_ok : checkTreeNode 11 72 6 [1,0,0,0,5,4,3,0,2,0] [] [] t3509 = true := by
  decide +kernel
def t3508 : CertTree := (.branch false t10976 [(1,t10977),(2,t10978),(4,t10979),(7,t10980),(9,t10981)])
theorem t3508_ok : checkTreeNode 11 72 6 [1,0,0,5,0,4,3,0,2,0] [] [] t3508 = true := by
  dsimp only [t3508, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t10976_ok,t10977_ok,t10978_ok,t10979_ok,t10980_ok,t10981_ok]
  decide +kernel
def t3507 : CertTree := (.branch false t10970 [(1,t10971),(3,t10972),(4,t10973),(7,t10974),(9,t10975)])
theorem t3507_ok : checkTreeNode 11 72 6 [1,0,5,0,0,4,3,0,2,0] [] [] t3507 = true := by
  dsimp only [t3507, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t10970_ok,t10971_ok,t10972_ok,t10973_ok,t10974_ok,t10975_ok]
  decide +kernel
def t3506 : CertTree := (.advance 0 2 t10969)
theorem t3506_ok : checkTreeNode 11 72 6 [1,5,0,0,0,4,3,0,2,0] [] [] t3506 = true := by
  dsimp only [t3506, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t10969_ok]
  decide +kernel
def t3505 : CertTree := (.dual 30 [(1,p 0x54a524a94838a41889e6962882),(2,p 0x54a524a94838841879a5922082),(2,p 0xa94a48a42069638e1882),(1,p 0xa94a48b10840a1082),(9,p 0x5294)] [])
theorem t3505_ok : checkTreeNode 11 72 6 [1,0,0,0,0,4,3,0,2,0] [5] [] t3505 = true := by
  decide +kernel
def t775 : CertTree := (.conflictDup 0 2 7 9)
theorem t775_ok : checkTreeNode 11 72 5 [1,4,0,0,0,0,0,3,2,0] [] [] t775 = true := by
  decide +kernel
def t774 : CertTree := (.dual 30 [(1,p 0xa94a48a520aaa89e6962882),(2,p 0xa94a48a520aa279a5922082),(2,p 0xa94a48a52079e69638e1882),(1,p 0xa94a48f34b10840a1082),(9,p 0x5294)] [])
theorem t774_ok : checkTreeNode 11 72 5 [1,0,0,0,0,0,0,3,2,0] [4] [] t774 = true := by
  decide +kernel
def t772 : CertTree := (.dual 10001 [(833,p 0x54a524529029472279a5922082),(834,p 0x54a524529029472279658e1882),(833,p 0x2a529234b10840a1082),(1667,p 0x5294)] [])
theorem t772_ok : checkTreeNode 11 72 5 [1,0,0,0,0,0,3,4,2,0] [] [] t772 = true := by
  decide +kernel
def t771 : CertTree := (.branch false t3505 [(1,t3506),(2,t3507),(3,t3508),(4,t3509),(7,t3510),(9,t3511)])
theorem t771_ok : checkTreeNode 11 72 5 [1,0,0,0,0,4,3,0,2,0] [] [] t771 = true := by
  dsimp only [t771, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t3505_ok,t3506_ok,t3507_ok,t3508_ok,t3509_ok,t3510_ok,t3511_ok]
  decide +kernel
end Pure11L72
