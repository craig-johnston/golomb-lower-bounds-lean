import Pure11L72C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000

namespace Pure11L72
open LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge
open LeapsInBounds.Golomb
def t227486 : CertTree := (.conflictDup 2 4 7 10)
theorem t227486_ok : checkTreeNode 11 72 16 [2,1,15,8,6,4,9,11,5,7] [] [] t227486 = true := by
  decide +kernel
def t227485 : CertTree := (.dual 30 [(1,p 0x34518828c2),(2,p 0x2c418820c2),(2,p 0x1c318818c2)] [])
theorem t227485_ok : checkTreeNode 11 72 16 [2,1,0,8,6,4,9,11,5,7] [15] [] t227485 = true := by
  decide +kernel
def t223905 : CertTree := (.branch false t227485 [(2,t227486)])
theorem t223905_ok : checkTreeNode 11 72 15 [2,1,0,8,6,4,9,11,5,7] [] [] t223905 = true := by
  dsimp only [t223905, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t227485_ok,t227486_ok]
  decide +kernel
def t215404 : CertTree := (.advance 3 5 t223905)
theorem t215404_ok : checkTreeNode 11 72 14 [2,1,0,8,6,4,9,11,5,7] [] [] t215404 = true := by
  dsimp only [t215404, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t223905_ok]
  decide +kernel
def t198001 : CertTree := (.conflictDup 4 7 7 9)
theorem t198001_ok : checkTreeNode 11 72 13 [2,1,0,9,7,4,6,12,5,8] [] [] t198001 = true := by
  decide +kernel
def t198000 : CertTree := (.conflictDup 1 3 8 10)
theorem t198000_ok : checkTreeNode 11 72 13 [2,1,12,9,7,4,6,0,5,8] [] [] t198000 = true := by
  decide +kernel
def t197999 : CertTree := (.dual 30 [(1,p 0xa94838a418420a34518828c2),(2,p 0x54a41c420c2c418820c2),(2,p 0x52101c318818c2)] [])
theorem t197999_ok : checkTreeNode 11 72 13 [2,1,0,9,7,4,6,0,5,8] [12] [] t197999 = true := by
  decide +kernel
def t197998 : CertTree := (.advance 5 7 t215404)
theorem t197998_ok : checkTreeNode 11 72 13 [2,1,0,8,6,4,9,11,5,7] [] [] t197998 = true := by
  dsimp only [t197998, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t215404_ok]
  decide +kernel
def t197997 : CertTree := (.conflictDup 4 7 7 9)
theorem t197997_ok : checkTreeNode 11 72 13 [2,1,0,9,6,4,7,12,5,8] [] [] t197997 = true := by
  decide +kernel
def t197996 : CertTree := (.conflictDup 1 3 8 10)
theorem t197996_ok : checkTreeNode 11 72 13 [2,1,12,9,6,4,7,0,5,8] [] [] t197996 = true := by
  decide +kernel
def t197995 : CertTree := (.dual 30 [(1,p 0xa94838a418420a34518828c2),(2,p 0x54a41c420c2c418820c2),(2,p 0x52101c318818c2)] [])
theorem t197995_ok : checkTreeNode 11 72 13 [2,1,0,9,6,4,7,0,5,8] [12] [] t197995 = true := by
  decide +kernel
def t170081 : CertTree := (.conflictDup 3 5 6 8)
theorem t170081_ok : checkTreeNode 11 72 12 [2,1,0,8,9,4,6,11,5,7] [] [] t170081 = true := by
  decide +kernel
def t170080 : CertTree := (.conflictDup 1 3 8 10)
theorem t170080_ok : checkTreeNode 11 72 12 [2,1,11,8,9,4,6,0,5,7] [] [] t170080 = true := by
  decide +kernel
def t170079 : CertTree := (.dual 30 [(1,p 0xa94838a418420a34518828c2),(2,p 0x54a41c420c2c418820c2),(2,p 0x52101c318818c2)] [])
theorem t170079_ok : checkTreeNode 11 72 12 [2,1,0,8,9,4,6,0,5,7] [11] [] t170079 = true := by
  decide +kernel
def t170078 : CertTree := (.branch false t197999 [(2,t198000),(7,t198001)])
theorem t170078_ok : checkTreeNode 11 72 12 [2,1,0,9,7,4,6,0,5,8] [] [] t170078 = true := by
  dsimp only [t170078, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t197999_ok,t198000_ok,t198001_ok]
  decide +kernel
def t170077 : CertTree := (.conflictDup 3 6 6 8)
theorem t170077_ok : checkTreeNode 11 72 12 [2,1,0,9,6,4,11,8,5,7] [] [] t170077 = true := by
  decide +kernel
def t170076 : CertTree := (.conflictDup 1 3 8 10)
theorem t170076_ok : checkTreeNode 11 72 12 [2,1,11,9,6,4,0,8,5,7] [] [] t170076 = true := by
  decide +kernel
def t170075 : CertTree := (.dual 30 [(1,p 0xa94730839439c834518828c2),(2,p 0x54839839ca2c418820c2),(2,p 0x1e39cc1c318818c2),(1,p 0x39ce)] [])
theorem t170075_ok : checkTreeNode 11 72 12 [2,1,0,9,6,4,0,8,5,7] [11] [] t170075 = true := by
  decide +kernel
def t170074 : CertTree := (.advance 8 10 t197998)
theorem t170074_ok : checkTreeNode 11 72 12 [2,1,0,8,6,4,9,11,5,7] [] [] t170074 = true := by
  dsimp only [t170074, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t197998_ok]
  decide +kernel
def t170073 : CertTree := (.conflictDup 1 3 8 10)
theorem t170073_ok : checkTreeNode 11 72 12 [2,1,11,8,6,4,9,0,5,7] [] [] t170073 = true := by
  decide +kernel
def t170072 : CertTree := (.dual 30 [(1,p 0xa94838a418420a34518828c2),(2,p 0x54a41c420c2c418820c2),(2,p 0x52101c318818c2)] [])
theorem t170072_ok : checkTreeNode 11 72 12 [2,1,0,8,6,4,9,0,5,7] [11] [] t170072 = true := by
  decide +kernel
def t170071 : CertTree := (.conflictDup 3 5 5 7)
theorem t170071_ok : checkTreeNode 11 72 12 [2,1,0,9,6,4,11,7,5,8] [] [] t170071 = true := by
  decide +kernel
def t170070 : CertTree := (.conflictDup 2 4 7 10)
theorem t170070_ok : checkTreeNode 11 72 12 [2,1,11,9,6,4,0,7,5,8] [] [] t170070 = true := by
  decide +kernel
def t170069 : CertTree := (.dual 30 [(1,p 0xa94730839439c834518828c2),(2,p 0x54839839ca2c418820c2),(2,p 0x1e39cc1c318818c2),(1,p 0x39ce)] [])
theorem t170069_ok : checkTreeNode 11 72 12 [2,1,0,9,6,4,0,7,5,8] [11] [] t170069 = true := by
  decide +kernel
def t170068 : CertTree := (.branch false t197995 [(2,t197996),(7,t197997)])
theorem t170068_ok : checkTreeNode 11 72 12 [2,1,0,9,6,4,7,0,5,8] [] [] t170068 = true := by
  dsimp only [t170068, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t197995_ok,t197996_ok,t197997_ok]
  decide +kernel
def t133694 : CertTree := (.conflictDup 3 5 7 10)
theorem t133694_ok : checkTreeNode 11 72 11 [2,1,0,8,10,4,9,7,5,6] [] [] t133694 = true := by
  decide +kernel
def t133693 : CertTree := (.conflictDup 1 3 8 10)
theorem t133693_ok : checkTreeNode 11 72 11 [2,1,10,8,0,4,9,7,5,6] [] [] t133693 = true := by
  decide +kernel
def t133692 : CertTree := (.dual 30 [(1,p 0x22394834518828c2),(2,p 0x1e31482c418820c2),(2,p 0x1a29481c318818c2),(1,p 0x294a)] [])
theorem t133692_ok : checkTreeNode 11 72 11 [2,1,0,8,0,4,9,7,5,6] [10] [] t133692 = true := by
  decide +kernel
def t133691 : CertTree := (.conflictDup 3 5 6 8)
theorem t133691_ok : checkTreeNode 11 72 11 [2,1,0,8,9,4,10,7,5,6] [] [] t133691 = true := by
  decide +kernel
def t133690 : CertTree := (.conflictDup 1 3 8 10)
theorem t133690_ok : checkTreeNode 11 72 11 [2,1,10,8,9,4,0,7,5,6] [] [] t133690 = true := by
  decide +kernel
def t133689 : CertTree := (.dual 30 [(1,p 0xa94730839439c834518828c2),(2,p 0x54839839ca2c418820c2),(2,p 0x1e39cc1c318818c2),(1,p 0x39ce)] [])
theorem t133689_ok : checkTreeNode 11 72 11 [2,1,0,8,9,4,0,7,5,6] [10] [] t133689 = true := by
  decide +kernel
def t133688 : CertTree := (.conflictDup 4 6 7 9)
theorem t133688_ok : checkTreeNode 11 72 11 [2,1,0,7,10,4,8,9,5,6] [] [] t133688 = true := by
  decide +kernel
def t133687 : CertTree := (.conflictDup 1 3 8 10)
theorem t133687_ok : checkTreeNode 11 72 11 [2,1,10,7,0,4,8,9,5,6] [] [] t133687 = true := by
  decide +kernel
def t133686 : CertTree := (.dual 30 [(1,p 0x22394834518828c2),(2,p 0x1e31482c418820c2),(2,p 0x1a29481c318818c2),(1,p 0x294a)] [])
theorem t133686_ok : checkTreeNode 11 72 11 [2,1,0,7,0,4,8,9,5,6] [10] [] t133686 = true := by
  decide +kernel
def t133685 : CertTree := (.conflictDup 4 7 7 10)
theorem t133685_ok : checkTreeNode 11 72 11 [2,1,0,7,9,4,8,10,5,6] [] [] t133685 = true := by
  decide +kernel
def t133684 : CertTree := (.conflictDup 1 3 8 10)
theorem t133684_ok : checkTreeNode 11 72 11 [2,1,10,7,9,4,8,0,5,6] [] [] t133684 = true := by
  decide +kernel
def t133683 : CertTree := (.dual 30 [(1,p 0xa94838a418420a34518828c2),(2,p 0x54a41c420c2c418820c2),(2,p 0x52101c318818c2)] [])
theorem t133683_ok : checkTreeNode 11 72 11 [2,1,0,7,9,4,8,0,5,6] [10] [] t133683 = true := by
  decide +kernel
def t133682 : CertTree := (.conflictDup 5 7 7 9)
theorem t133682_ok : checkTreeNode 11 72 11 [2,1,0,7,8,4,10,9,5,6] [] [] t133682 = true := by
  decide +kernel
def t133681 : CertTree := (.conflictDup 1 3 8 10)
theorem t133681_ok : checkTreeNode 11 72 11 [2,1,10,7,8,4,0,9,5,6] [] [] t133681 = true := by
  decide +kernel
def t133680 : CertTree := (.dual 30 [(1,p 0xa94730839439c834518828c2),(2,p 0x54839839ca2c418820c2),(2,p 0x1e39cc1c318818c2),(1,p 0x39ce)] [])
theorem t133680_ok : checkTreeNode 11 72 11 [2,1,0,7,8,4,0,9,5,6] [10] [] t133680 = true := by
  decide +kernel
def t133679 : CertTree := (.conflictDup 4 7 7 10)
theorem t133679_ok : checkTreeNode 11 72 11 [2,1,0,7,8,4,9,10,5,6] [] [] t133679 = true := by
  decide +kernel
def t133678 : CertTree := (.conflictDup 1 3 8 10)
theorem t133678_ok : checkTreeNode 11 72 11 [2,1,10,7,8,4,9,0,5,6] [] [] t133678 = true := by
  decide +kernel
def t133677 : CertTree := (.dual 30 [(1,p 0xa94838a418420a34518828c2),(2,p 0x54a41c420c2c418820c2),(2,p 0x52101c318818c2)] [])
theorem t133677_ok : checkTreeNode 11 72 11 [2,1,0,7,8,4,9,0,5,6] [10] [] t133677 = true := by
  decide +kernel
def t133676 : CertTree := (.conflictDup 3 5 7 10)
theorem t133676_ok : checkTreeNode 11 72 11 [2,1,0,8,10,4,9,6,5,7] [] [] t133676 = true := by
  decide +kernel
def t133675 : CertTree := (.conflictDup 2 4 7 10)
theorem t133675_ok : checkTreeNode 11 72 11 [2,1,10,8,0,4,9,6,5,7] [] [] t133675 = true := by
  decide +kernel
def t133674 : CertTree := (.dual 30 [(1,p 0x22394834518828c2),(2,p 0x1e31482c418820c2),(2,p 0x1a29481c318818c2),(1,p 0x294a)] [])
theorem t133674_ok : checkTreeNode 11 72 11 [2,1,0,8,0,4,9,6,5,7] [10] [] t133674 = true := by
  decide +kernel
def t133673 : CertTree := (.conflictDup 3 6 6 9)
theorem t133673_ok : checkTreeNode 11 72 11 [2,1,0,8,9,4,10,6,5,7] [] [] t133673 = true := by
  decide +kernel
def t133672 : CertTree := (.conflictDup 2 4 7 10)
theorem t133672_ok : checkTreeNode 11 72 11 [2,1,10,8,9,4,0,6,5,7] [] [] t133672 = true := by
  decide +kernel
def t133671 : CertTree := (.dual 30 [(1,p 0xa94730839439c834518828c2),(2,p 0x54839839ca2c418820c2),(2,p 0x1e39cc1c318818c2),(1,p 0x39ce)] [])
theorem t133671_ok : checkTreeNode 11 72 11 [2,1,0,8,9,4,0,6,5,7] [10] [] t133671 = true := by
  decide +kernel
def t133670 : CertTree := (.conflictDup 5 7 8 10)
theorem t133670_ok : checkTreeNode 11 72 11 [2,1,0,7,8,4,10,6,5,9] [] [] t133670 = true := by
  decide +kernel
def t133669 : CertTree := (.conflictDup 0 4 7 10)
theorem t133669_ok : checkTreeNode 11 72 11 [2,1,10,7,8,4,0,6,5,9] [] [] t133669 = true := by
  decide +kernel
def t133668 : CertTree := (.dual 30 [(1,p 0xa94730839439c834518828c2),(2,p 0x54839839ca2c418820c2),(2,p 0x1e39cc1c318818c2),(1,p 0x39ce)] [])
theorem t133668_ok : checkTreeNode 11 72 11 [2,1,0,7,8,4,0,6,5,9] [10] [] t133668 = true := by
  decide +kernel
def t133667 : CertTree := (.branch false t170079 [(2,t170080),(7,t170081)])
theorem t133667_ok : checkTreeNode 11 72 11 [2,1,0,8,9,4,6,0,5,7] [] [] t133667 = true := by
  dsimp only [t133667, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t170079_ok,t170080_ok,t170081_ok]
  decide +kernel
def t133666 : CertTree := (.advance 4 6 t170078)
theorem t133666_ok : checkTreeNode 11 72 11 [2,1,0,9,7,4,6,0,5,8] [] [] t133666 = true := by
  dsimp only [t133666, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t170078_ok]
  decide +kernel
def t133665 : CertTree := (.branch false t170075 [(2,t170076),(6,t170077)])
theorem t133665_ok : checkTreeNode 11 72 11 [2,1,0,9,6,4,0,8,5,7] [] [] t133665 = true := by
  dsimp only [t133665, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t170075_ok,t170076_ok,t170077_ok]
  decide +kernel
def t133664 : CertTree := (.branch false t170072 [(2,t170073),(7,t170074)])
theorem t133664_ok : checkTreeNode 11 72 11 [2,1,0,8,6,4,9,0,5,7] [] [] t133664 = true := by
  dsimp only [t133664, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t170072_ok,t170073_ok,t170074_ok]
  decide +kernel
def t133663 : CertTree := (.branch false t170069 [(2,t170070),(6,t170071)])
theorem t133663_ok : checkTreeNode 11 72 11 [2,1,0,9,6,4,0,7,5,8] [] [] t133663 = true := by
  dsimp only [t133663, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t170069_ok,t170070_ok,t170071_ok]
  decide +kernel
def t133662 : CertTree := (.advance 5 7 t170068)
theorem t133662_ok : checkTreeNode 11 72 11 [2,1,0,9,6,4,7,0,5,8] [] [] t133662 = true := by
  dsimp only [t133662, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t170068_ok]
  decide +kernel
def t94210 : CertTree := (.branch false t133692 [(2,t133693),(4,t133694)])
theorem t94210_ok : checkTreeNode 11 72 10 [2,1,0,8,0,4,9,7,5,6] [] [] t94210 = true := by
  dsimp only [t94210, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t133692_ok,t133693_ok,t133694_ok]
  decide +kernel
def t94209 : CertTree := (.branch false t133689 [(2,t133690),(6,t133691)])
theorem t94209_ok : checkTreeNode 11 72 10 [2,1,0,8,9,4,0,7,5,6] [] [] t94209 = true := by
  dsimp only [t94209, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t133689_ok,t133690_ok,t133691_ok]
  decide +kernel
def t94208 : CertTree := (.conflictDup 1 4 7 10)
theorem t94208_ok : checkTreeNode 11 72 10 [2,1,9,8,0,4,0,7,5,6] [] [] t94208 = true := by
  decide +kernel
def t94207 : CertTree := (.dual 30 [(1,p 0x1528e622394834518828c2),(2,p 0x1520e61e31482c418820c2),(2,p 0xf1ce61a29481c318818c2),(1,p 0x739c294a)] [])
theorem t94207_ok : checkTreeNode 11 72 10 [2,1,0,8,0,4,0,7,5,6] [9] [] t94207 = true := by
  decide +kernel
def t94206 : CertTree := (.conflictDup 5 7 7 9)
theorem t94206_ok : checkTreeNode 11 72 10 [2,1,0,7,0,4,9,8,5,6] [] [] t94206 = true := by
  decide +kernel
def t94205 : CertTree := (.conflictDup 4 6 7 9)
theorem t94205_ok : checkTreeNode 11 72 10 [2,1,0,7,9,4,0,8,5,6] [] [] t94205 = true := by
  decide +kernel
def t94204 : CertTree := (.conflictDup 0 4 7 10)
theorem t94204_ok : checkTreeNode 11 72 10 [2,1,9,7,0,4,0,8,5,6] [] [] t94204 = true := by
  decide +kernel
def t94203 : CertTree := (.dual 30 [(1,p 0x1528e622394834518828c2),(2,p 0x1520e61e31482c418820c2),(2,p 0xf1ce61a29481c318818c2),(1,p 0x739c294a)] [])
theorem t94203_ok : checkTreeNode 11 72 10 [2,1,0,7,0,4,0,8,5,6] [9] [] t94203 = true := by
  decide +kernel
def t94202 : CertTree := (.branch false t133686 [(2,t133687),(4,t133688)])
theorem t94202_ok : checkTreeNode 11 72 10 [2,1,0,7,0,4,8,9,5,6] [] [] t94202 = true := by
  dsimp only [t94202, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t133686_ok,t133687_ok,t133688_ok]
  decide +kernel
def t94201 : CertTree := (.branch false t133683 [(2,t133684),(7,t133685)])
theorem t94201_ok : checkTreeNode 11 72 10 [2,1,0,7,9,4,8,0,5,6] [] [] t94201 = true := by
  dsimp only [t94201, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t133683_ok,t133684_ok,t133685_ok]
  decide +kernel
def t94200 : CertTree := (.conflictDup 0 3 5 7)
theorem t94200_ok : checkTreeNode 11 72 10 [2,1,9,7,0,4,8,0,5,6] [] [] t94200 = true := by
  decide +kernel
def t94199 : CertTree := (.dual 30 [(1,p 0x2a520e290622394834518828c2),(2,p 0x2a520e21061e31482c418820c2),(2,p 0x29081a29481c318818c2),(1,p 0x294a)] [])
theorem t94199_ok : checkTreeNode 11 72 10 [2,1,0,7,0,4,8,0,5,6] [9] [] t94199 = true := by
  decide +kernel
def t94198 : CertTree := (.branch false t133680 [(2,t133681),(6,t133682)])
theorem t94198_ok : checkTreeNode 11 72 10 [2,1,0,7,8,4,0,9,5,6] [] [] t94198 = true := by
  dsimp only [t94198, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t133680_ok,t133681_ok,t133682_ok]
  decide +kernel
def t94197 : CertTree := (.branch false t133677 [(2,t133678),(7,t133679)])
theorem t94197_ok : checkTreeNode 11 72 10 [2,1,0,7,8,4,9,0,5,6] [] [] t94197 = true := by
  dsimp only [t94197, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t133677_ok,t133678_ok,t133679_ok]
  decide +kernel
def t94196 : CertTree := (.conflictDup 0 3 4 6)
theorem t94196_ok : checkTreeNode 11 72 10 [2,1,9,7,8,4,0,0,5,6] [] [] t94196 = true := by
  decide +kernel
def t94195 : CertTree := (.dual 30 [(1,p 0x2aa94730839439c834518828c2),(2,p 0x1554839839ca2c418820c2),(2,p 0xa9e39cc1c318818c2),(1,p 0x39ce)] [])
theorem t94195_ok : checkTreeNode 11 72 10 [2,1,0,7,8,4,0,0,5,6] [9] [] t94195 = true := by
  decide +kernel
def t94194 : CertTree := (.branch false t133674 [(2,t133675),(4,t133676)])
theorem t94194_ok : checkTreeNode 11 72 10 [2,1,0,8,0,4,9,6,5,7] [] [] t94194 = true := by
  dsimp only [t94194, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t133674_ok,t133675_ok,t133676_ok]
  decide +kernel
def t94193 : CertTree := (.branch false t133671 [(2,t133672),(6,t133673)])
theorem t94193_ok : checkTreeNode 11 72 10 [2,1,0,8,9,4,0,6,5,7] [] [] t94193 = true := by
  dsimp only [t94193, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t133671_ok,t133672_ok,t133673_ok]
  decide +kernel
def t94192 : CertTree := (.conflictDup 0 3 8 10)
theorem t94192_ok : checkTreeNode 11 72 10 [2,1,9,8,0,4,0,6,5,7] [] [] t94192 = true := by
  decide +kernel
def t94191 : CertTree := (.dual 30 [(1,p 0x1528e622394834518828c2),(2,p 0x1520e61e31482c418820c2),(2,p 0xf1ce61a29481c318818c2),(1,p 0x739c294a)] [])
theorem t94191_ok : checkTreeNode 11 72 10 [2,1,0,8,0,4,0,6,5,7] [9] [] t94191 = true := by
  decide +kernel
def t94190 : CertTree := (.conflictDup 5 7 8 10)
theorem t94190_ok : checkTreeNode 11 72 10 [2,1,0,7,0,4,9,6,5,8] [] [] t94190 = true := by
  decide +kernel
def t94189 : CertTree := (.conflictDup 4 6 8 10)
theorem t94189_ok : checkTreeNode 11 72 10 [2,1,0,7,9,4,0,6,5,8] [] [] t94189 = true := by
  decide +kernel
def t94188 : CertTree := (.conflictDup 0 4 7 10)
theorem t94188_ok : checkTreeNode 11 72 10 [2,1,9,7,0,4,0,6,5,8] [] [] t94188 = true := by
  decide +kernel
def t94187 : CertTree := (.dual 30 [(1,p 0x1528e622394834518828c2),(2,p 0x1520e61e31482c418820c2),(2,p 0xf1ce61a29481c318818c2),(1,p 0x739c294a)] [])
theorem t94187_ok : checkTreeNode 11 72 10 [2,1,0,7,0,4,0,6,5,8] [9] [] t94187 = true := by
  decide +kernel
def t94186 : CertTree := (.branch false t133668 [(2,t133669),(6,t133670)])
theorem t94186_ok : checkTreeNode 11 72 10 [2,1,0,7,8,4,0,6,5,9] [] [] t94186 = true := by
  dsimp only [t94186, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t133668_ok,t133669_ok,t133670_ok]
  decide +kernel
def t94185 : CertTree := (.conflictDup 3 5 6 8)
theorem t94185_ok : checkTreeNode 11 72 10 [2,1,0,7,8,4,9,6,5,0] [] [] t94185 = true := by
  decide +kernel
def t94184 : CertTree := (.conflictDup 0 3 4 6)
theorem t94184_ok : checkTreeNode 11 72 10 [2,1,9,7,8,4,0,6,5,0] [] [] t94184 = true := by
  decide +kernel
def t94183 : CertTree := (.dual 30 [(1,p 0xa94a48a520a94730839439c834518828c2),(2,p 0x54a524529054839839ca2c418820c2),(2,p 0x2a529229481e39cc1c318818c2),(1,p 0x54a52439ce),(9,p 0x5294)] [])
theorem t94183_ok : checkTreeNode 11 72 10 [2,1,0,7,8,4,0,6,5,0] [9] [] t94183 = true := by
  decide +kernel
def t94182 : CertTree := (.dual 10002 [(833,p 0x22394824418820c2),(834,p 0x1e314824418820c2)] [])
theorem t94182_ok : checkTreeNode 11 72 10 [2,1,0,8,0,4,6,9,5,7] [] [] t94182 = true := by
  decide +kernel
def t94181 : CertTree := (.advance 5 7 t133667)
theorem t94181_ok : checkTreeNode 11 72 10 [2,1,0,8,9,4,6,0,5,7] [] [] t94181 = true := by
  dsimp only [t94181, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t133667_ok]
  decide +kernel
def t94180 : CertTree := (.conflictDup 0 3 8 10)
theorem t94180_ok : checkTreeNode 11 72 10 [2,1,9,8,0,4,6,0,5,7] [] [] t94180 = true := by
  decide +kernel
def t94179 : CertTree := (.dual 30 [(1,p 0x2a520e290622394834518828c2),(2,p 0x2a520e21061e31482c418820c2),(2,p 0x29081a29481c318818c2),(1,p 0x294a)] [])
theorem t94179_ok : checkTreeNode 11 72 10 [2,1,0,8,0,4,6,0,5,7] [9] [] t94179 = true := by
  decide +kernel
def t94178 : CertTree := (.dual 10000 [(667,p 0xd1c318818c2),(2666,p 0xb1c318818c2),(2667,p 0x2108)] [])
theorem t94178_ok : checkTreeNode 11 72 10 [2,1,0,0,7,4,6,9,5,8] [] [] t94178 = true := by
  decide +kernel
def t94177 : CertTree := (.advance 5 7 t133666)
theorem t94177_ok : checkTreeNode 11 72 10 [2,1,0,9,7,4,6,0,5,8] [] [] t94177 = true := by
  dsimp only [t94177, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t133666_ok]
  decide +kernel
def t94176 : CertTree := (.conflictDup 1 3 5 7)
theorem t94176_ok : checkTreeNode 11 72 10 [2,1,9,0,7,4,6,0,5,8] [] [] t94176 = true := by
  decide +kernel
def t94175 : CertTree := (.dual 30 [(1,p 0x2a520e290610828f34518828c2),(2,p 0x15290710830d2c418820c2),(2,p 0x14840b1c318818c2),(1,p 0x2108)] [])
theorem t94175_ok : checkTreeNode 11 72 10 [2,1,0,0,7,4,6,0,5,8] [9] [] t94175 = true := by
  decide +kernel
def t94174 : CertTree := (.dual 13 [(1,p 0x2239482c418820c2),(1,p 0x1e314824418820c2)] [])
theorem t94174_ok : checkTreeNode 11 72 10 [2,1,0,7,0,4,6,9,5,8] [] [] t94174 = true := by
  decide +kernel
def t94173 : CertTree := (.conflictDup 4 6 8 10)
theorem t94173_ok : checkTreeNode 11 72 10 [2,1,0,7,9,4,6,0,5,8] [] [] t94173 = true := by
  decide +kernel
def t94172 : CertTree := (.conflictDup 1 3 5 7)
theorem t94172_ok : checkTreeNode 11 72 10 [2,1,9,7,0,4,6,0,5,8] [] [] t94172 = true := by
  decide +kernel
def t94171 : CertTree := (.dual 30 [(1,p 0x2a520e290622394834518828c2),(2,p 0x2a520e21061e31482c418820c2),(2,p 0x29081a29481c318818c2),(1,p 0x294a)] [])
theorem t94171_ok : checkTreeNode 11 72 10 [2,1,0,7,0,4,6,0,5,8] [9] [] t94171 = true := by
  decide +kernel
def t94170 : CertTree := (.conflictDup 5 7 7 9)
theorem t94170_ok : checkTreeNode 11 72 10 [2,1,0,0,6,4,9,8,5,7] [] [] t94170 = true := by
  decide +kernel
def t94169 : CertTree := (.advance 4 6 t133665)
theorem t94169_ok : checkTreeNode 11 72 10 [2,1,0,9,6,4,0,8,5,7] [] [] t94169 = true := by
  dsimp only [t94169, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t133665_ok]
  decide +kernel
def t94168 : CertTree := (.conflictDup 0 3 8 10)
theorem t94168_ok : checkTreeNode 11 72 10 [2,1,9,0,6,4,0,8,5,7] [] [] t94168 = true := by
  decide +kernel
def t94167 : CertTree := (.dual 30 [(1,p 0x1528e610728f34518828c2),(2,p 0x1520e60e728d2c418820c2),(2,p 0x78e730b1c318818c2),(1,p 0x739c2108)] [])
theorem t94167_ok : checkTreeNode 11 72 10 [2,1,0,0,6,4,0,8,5,7] [9] [] t94167 = true := by
  decide +kernel
def t94166 : CertTree := (.conflictDup 3 5 7 9)
theorem t94166_ok : checkTreeNode 11 72 10 [2,1,0,8,6,4,0,9,5,7] [] [] t94166 = true := by
  decide +kernel
def t94165 : CertTree := (.advance 4 6 t133664)
theorem t94165_ok : checkTreeNode 11 72 10 [2,1,0,8,6,4,9,0,5,7] [] [] t94165 = true := by
  dsimp only [t94165, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t133664_ok]
  decide +kernel
def t94164 : CertTree := (.conflictDup 0 3 8 10)
theorem t94164_ok : checkTreeNode 11 72 10 [2,1,9,8,6,4,0,0,5,7] [] [] t94164 = true := by
  decide +kernel
def t94163 : CertTree := (.dual 30 [(1,p 0x2aa94730839439c834518828c2),(2,p 0x1554839839ca2c418820c2),(2,p 0xa9e39cc1c318818c2),(1,p 0x39ce)] [])
theorem t94163_ok : checkTreeNode 11 72 10 [2,1,0,8,6,4,0,0,5,7] [9] [] t94163 = true := by
  decide +kernel
def t94162 : CertTree := (.conflictDup 5 7 8 10)
theorem t94162_ok : checkTreeNode 11 72 10 [2,1,0,0,6,4,9,7,5,8] [] [] t94162 = true := by
  decide +kernel
def t94161 : CertTree := (.advance 4 6 t133663)
theorem t94161_ok : checkTreeNode 11 72 10 [2,1,0,9,6,4,0,7,5,8] [] [] t94161 = true := by
  dsimp only [t94161, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t133663_ok]
  decide +kernel
def t94160 : CertTree := (.conflictDup 0 3 7 9)
theorem t94160_ok : checkTreeNode 11 72 10 [2,1,9,0,6,4,0,7,5,8] [] [] t94160 = true := by
  decide +kernel
def t94159 : CertTree := (.dual 30 [(1,p 0x1528e610728f34518828c2),(2,p 0x1520e60e728d2c418820c2),(2,p 0x78e730b1c318818c2),(1,p 0x739c2108)] [])
theorem t94159_ok : checkTreeNode 11 72 10 [2,1,0,0,6,4,0,7,5,8] [9] [] t94159 = true := by
  decide +kernel
def t94158 : CertTree := (.conflictDup 3 5 8 10)
theorem t94158_ok : checkTreeNode 11 72 10 [2,1,0,8,6,4,0,7,5,9] [] [] t94158 = true := by
  decide +kernel
def t94157 : CertTree := (.dual 30 [(1,p 0x15294914a40a51c528c34518828c2),(2,p 0xa94a48a520528e2c418820c2),(2,p 0x54a52452901c318818c2),(1,p 0x2a5292),(9,p 0x5294)] [])
theorem t94157_ok : checkTreeNode 11 72 10 [2,1,0,8,6,4,9,7,5,0] [] [] t94157 = true := by
  decide +kernel
def t94156 : CertTree := (.conflictDup 0 3 7 9)
theorem t94156_ok : checkTreeNode 11 72 10 [2,1,9,8,6,4,0,7,5,0] [] [] t94156 = true := by
  decide +kernel
def t94155 : CertTree := (.dual 30 [(1,p 0xa94a48a520a94730839439c834518828c2),(2,p 0x54a524529054839839ca2c418820c2),(2,p 0x2a529229481e39cc1c318818c2),(1,p 0x54a52439ce),(9,p 0x5294)] [])
theorem t94155_ok : checkTreeNode 11 72 10 [2,1,0,8,6,4,0,7,5,0] [9] [] t94155 = true := by
  decide +kernel
def t94154 : CertTree := (.dual 10000 [(667,p 0xd1c318818c2),(2666,p 0xb1c318818c2),(2667,p 0x2108)] [])
theorem t94154_ok : checkTreeNode 11 72 10 [2,1,0,0,6,4,7,9,5,8] [] [] t94154 = true := by
  decide +kernel
def t94153 : CertTree := (.advance 4 6 t133662)
theorem t94153_ok : checkTreeNode 11 72 10 [2,1,0,9,6,4,7,0,5,8] [] [] t94153 = true := by
  dsimp only [t94153, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t133662_ok]
  decide +kernel
def t94152 : CertTree := (.conflictDup 1 3 4 6)
theorem t94152_ok : checkTreeNode 11 72 10 [2,1,9,0,6,4,7,0,5,8] [] [] t94152 = true := by
  decide +kernel
def t94151 : CertTree := (.dual 30 [(1,p 0x2a520e290610828f34518828c2),(2,p 0x15290710830d2c418820c2),(2,p 0x14840b1c318818c2),(1,p 0x2108)] [])
theorem t94151_ok : checkTreeNode 11 72 10 [2,1,0,0,6,4,7,0,5,8] [9] [] t94151 = true := by
  decide +kernel
def t94150 : CertTree := (.conflictDup 5 7 7 9)
theorem t94150_ok : checkTreeNode 11 72 10 [2,1,0,6,0,4,9,8,5,7] [] [] t94150 = true := by
  decide +kernel
def t94149 : CertTree := (.conflictDup 4 6 7 9)
theorem t94149_ok : checkTreeNode 11 72 10 [2,1,0,6,9,4,0,8,5,7] [] [] t94149 = true := by
  decide +kernel
def t94148 : CertTree := (.conflictDup 0 3 8 10)
theorem t94148_ok : checkTreeNode 11 72 10 [2,1,9,6,0,4,0,8,5,7] [] [] t94148 = true := by
  decide +kernel
def t94147 : CertTree := (.dual 30 [(1,p 0x1528e622394834518828c2),(2,p 0x1520e61e31482c418820c2),(2,p 0xf1ce61a29481c318818c2),(1,p 0x739c294a)] [])
theorem t94147_ok : checkTreeNode 11 72 10 [2,1,0,6,0,4,0,8,5,7] [9] [] t94147 = true := by
  decide +kernel
def t94146 : CertTree := (.conflictDup 5 7 8 10)
theorem t94146_ok : checkTreeNode 11 72 10 [2,1,0,6,0,4,9,7,5,8] [] [] t94146 = true := by
  decide +kernel
def t94145 : CertTree := (.conflictDup 4 6 8 10)
theorem t94145_ok : checkTreeNode 11 72 10 [2,1,0,6,9,4,0,7,5,8] [] [] t94145 = true := by
  decide +kernel
def t94144 : CertTree := (.conflictDup 0 3 7 9)
theorem t94144_ok : checkTreeNode 11 72 10 [2,1,9,6,0,4,0,7,5,8] [] [] t94144 = true := by
  decide +kernel
def t94143 : CertTree := (.dual 30 [(1,p 0x1528e622394834518828c2),(2,p 0x1520e61e31482c418820c2),(2,p 0xf1ce61a29481c318818c2),(1,p 0x739c294a)] [])
theorem t94143_ok : checkTreeNode 11 72 10 [2,1,0,6,0,4,0,7,5,8] [9] [] t94143 = true := by
  decide +kernel
def t94142 : CertTree := (.dual 6 [(1,p 0x1e394824418820c2)] [])
theorem t94142_ok : checkTreeNode 11 72 10 [2,1,0,6,0,4,7,9,5,8] [] [] t94142 = true := by
  decide +kernel
def t94141 : CertTree := (.conflictDup 4 6 8 10)
theorem t94141_ok : checkTreeNode 11 72 10 [2,1,0,6,9,4,7,0,5,8] [] [] t94141 = true := by
  decide +kernel
def t94140 : CertTree := (.dual 2 [(2,p 0x8420294a)] [])
theorem t94140_ok : checkTreeNode 11 72 10 [2,1,9,6,0,4,7,0,5,8] [] [] t94140 = true := by
  decide +kernel
def t94139 : CertTree := (.dual 30 [(1,p 0x2a520e290622394834518828c2),(2,p 0x2a520e21061e31482c418820c2),(2,p 0x29081a29481c318818c2),(1,p 0x294a)] [])
theorem t94139_ok : checkTreeNode 11 72 10 [2,1,0,6,0,4,7,0,5,8] [9] [] t94139 = true := by
  decide +kernel
def t57270 : CertTree := (.conflictDup 5 7 7 9)
theorem t57270_ok : checkTreeNode 11 72 9 [2,1,0,0,0,4,8,7,5,6] [] [] t57270 = true := by
  decide +kernel
def t57269 : CertTree := (.conflictDup 4 6 7 9)
theorem t57269_ok : checkTreeNode 11 72 9 [2,1,0,0,8,4,0,7,5,6] [] [] t57269 = true := by
  decide +kernel
def t57268 : CertTree := (.branch false t94207 [(2,t94208),(4,t94209),(6,t94210)])
theorem t57268_ok : checkTreeNode 11 72 9 [2,1,0,8,0,4,0,7,5,6] [] [] t57268 = true := by
  dsimp only [t57268, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t94207_ok,t94208_ok,t94209_ok,t94210_ok]
  decide +kernel
def t57267 : CertTree := (.conflictDup 0 3 8 10)
theorem t57267_ok : checkTreeNode 11 72 9 [2,1,8,0,0,4,0,7,5,6] [] [] t57267 = true := by
  decide +kernel
def t57266 : CertTree := (.dual 30 [(1,p 0x2a51cc44f34518828c2),(2,p 0x2a41cc3cd2c418820c2),(2,p 0x1e39cc34b1c318818c2),(1,p 0x1ce7162108)] [])
theorem t57266_ok : checkTreeNode 11 72 9 [2,1,0,0,0,4,0,7,5,6] [8] [] t57266 = true := by
  decide +kernel
def t57265 : CertTree := (.branch false t94203 [(2,t94204),(4,t94205),(6,t94206)])
theorem t57265_ok : checkTreeNode 11 72 9 [2,1,0,7,0,4,0,8,5,6] [] [] t57265 = true := by
  dsimp only [t57265, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t94203_ok,t94204_ok,t94205_ok,t94206_ok]
  decide +kernel
def t57264 : CertTree := (.branch false t94199 [(2,t94200),(4,t94201),(7,t94202)])
theorem t57264_ok : checkTreeNode 11 72 9 [2,1,0,7,0,4,8,0,5,6] [] [] t57264 = true := by
  dsimp only [t57264, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t94199_ok,t94200_ok,t94201_ok,t94202_ok]
  decide +kernel
def t57263 : CertTree := (.branch false t94195 [(2,t94196),(6,t94197),(7,t94198)])
theorem t57263_ok : checkTreeNode 11 72 9 [2,1,0,7,8,4,0,0,5,6] [] [] t57263 = true := by
  dsimp only [t57263, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t94195_ok,t94196_ok,t94197_ok,t94198_ok]
  decide +kernel
def t57262 : CertTree := (.conflictDup 0 3 8 10)
theorem t57262_ok : checkTreeNode 11 72 9 [2,1,8,7,0,4,0,0,5,6] [] [] t57262 = true := by
  decide +kernel
def t57261 : CertTree := (.dual 30 [(1,p 0x55528e622394834518828c2),(2,p 0x55520e61e31482c418820c2),(2,p 0x54f1ce61a29481c318818c2),(1,p 0x739c294a)] [])
theorem t57261_ok : checkTreeNode 11 72 9 [2,1,0,7,0,4,0,0,5,6] [8] [] t57261 = true := by
  decide +kernel
def t57260 : CertTree := (.conflictDup 5 7 8 10)
theorem t57260_ok : checkTreeNode 11 72 9 [2,1,0,0,0,4,8,6,5,7] [] [] t57260 = true := by
  decide +kernel
def t57259 : CertTree := (.conflictDup 4 6 8 10)
theorem t57259_ok : checkTreeNode 11 72 9 [2,1,0,0,8,4,0,6,5,7] [] [] t57259 = true := by
  decide +kernel
def t57258 : CertTree := (.branch false t94191 [(2,t94192),(4,t94193),(6,t94194)])
theorem t57258_ok : checkTreeNode 11 72 9 [2,1,0,8,0,4,0,6,5,7] [] [] t57258 = true := by
  dsimp only [t57258, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t94191_ok,t94192_ok,t94193_ok,t94194_ok]
  decide +kernel
def t57257 : CertTree := (.conflictDup 0 3 7 9)
theorem t57257_ok : checkTreeNode 11 72 9 [2,1,8,0,0,4,0,6,5,7] [] [] t57257 = true := by
  decide +kernel
def t57256 : CertTree := (.dual 30 [(1,p 0x2a51cc44f34518828c2),(2,p 0x2a41cc3cd2c418820c2),(2,p 0x1e39cc34b1c318818c2),(1,p 0x1ce7162108)] [])
theorem t57256_ok : checkTreeNode 11 72 9 [2,1,0,0,0,4,0,6,5,7] [8] [] t57256 = true := by
  decide +kernel
def t57255 : CertTree := (.branch false t94187 [(2,t94188),(4,t94189),(6,t94190)])
theorem t57255_ok : checkTreeNode 11 72 9 [2,1,0,7,0,4,0,6,5,8] [] [] t57255 = true := by
  dsimp only [t57255, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t94187_ok,t94188_ok,t94189_ok,t94190_ok]
  decide +kernel
def t57254 : CertTree := (.dual 10002 [(833,p 0x54a5245290294722394824418820c2),(834,p 0x2a529229481e314824418820c2)] [])
theorem t57254_ok : checkTreeNode 11 72 9 [2,1,0,7,0,4,8,6,5,0] [] [] t57254 = true := by
  decide +kernel
def t57253 : CertTree := (.branch false t94183 [(2,t94184),(6,t94185),(9,t94186)])
theorem t57253_ok : checkTreeNode 11 72 9 [2,1,0,7,8,4,0,6,5,0] [] [] t57253 = true := by
  dsimp only [t57253, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t94183_ok,t94184_ok,t94185_ok,t94186_ok]
  decide +kernel
def t57252 : CertTree := (.conflictDup 0 3 7 9)
theorem t57252_ok : checkTreeNode 11 72 9 [2,1,8,7,0,4,0,6,5,0] [] [] t57252 = true := by
  decide +kernel
def t57251 : CertTree := (.dual 30 [(1,p 0x15294914a41528e622394834518828c2),(2,p 0x15294914a41520e61e31482c418820c2),(2,p 0x15294914a40f1ce61a29481c318818c2),(1,p 0xa94a48739c294a),(9,p 0x5294)] [])
theorem t57251_ok : checkTreeNode 11 72 9 [2,1,0,7,0,4,0,6,5,0] [8] [] t57251 = true := by
  decide +kernel
def t57250 : CertTree := (.dual 9999 [(1111,p 0x44f24418820c2),(370,p 0x3cb24418820c2),(371,p 0x3491c318818c2)] [])
theorem t57250_ok : checkTreeNode 11 72 9 [2,1,0,0,0,4,6,8,5,7] [] [] t57250 = true := by
  decide +kernel
def t57249 : CertTree := (.conflictDup 4 6 8 10)
theorem t57249_ok : checkTreeNode 11 72 9 [2,1,0,0,8,4,6,0,5,7] [] [] t57249 = true := by
  decide +kernel
def t57248 : CertTree := (.branch false t94179 [(2,t94180),(4,t94181),(7,t94182)])
theorem t57248_ok : checkTreeNode 11 72 9 [2,1,0,8,0,4,6,0,5,7] [] [] t57248 = true := by
  dsimp only [t57248, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t94179_ok,t94180_ok,t94181_ok,t94182_ok]
  decide +kernel
def t57247 : CertTree := (.dual 10000 [(10000,p 0x2108162108)] [])
theorem t57247_ok : checkTreeNode 11 72 9 [2,1,8,0,0,4,6,0,5,7] [] [] t57247 = true := by
  decide +kernel
def t57246 : CertTree := (.dual 30 [(1,p 0x54a41c520c44f34518828c2),(2,p 0x54a41c420c3cd2c418820c2),(2,p 0x521034b1c318818c2),(1,p 0x162108)] [])
theorem t57246_ok : checkTreeNode 11 72 9 [2,1,0,0,0,4,6,0,5,7] [8] [] t57246 = true := by
  decide +kernel
def t57245 : CertTree := (.branch false t94175 [(2,t94176),(3,t94177),(7,t94178)])
theorem t57245_ok : checkTreeNode 11 72 9 [2,1,0,0,7,4,6,0,5,8] [] [] t57245 = true := by
  dsimp only [t57245, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t94175_ok,t94176_ok,t94177_ok,t94178_ok]
  decide +kernel
def t57244 : CertTree := (.dual 30 [(1,p 0x54a5245290294714a30f34518828c2),(2,p 0x2a5292294814a38d2c418820c2),(2,p 0x15294914a40b1c318818c2),(1,p 0x54a5242108),(9,p 0x5294)] [])
theorem t57244_ok : checkTreeNode 11 72 9 [2,1,0,0,7,4,6,8,5,0] [] [] t57244 = true := by
  decide +kernel
def t57243 : CertTree := (.dual 9997 [(625,p 0xa94a49529071483094144a0834618830c2),(208,p 0x54a524a948389418420a34618830c2)] [])
theorem t57243_ok : checkTreeNode 11 72 9 [2,1,0,8,7,4,6,0,5,0] [] [] t57243 = true := by
  decide +kernel
def t57242 : CertTree := (.conflictDup 0 3 4 6)
theorem t57242_ok : checkTreeNode 11 72 9 [2,1,8,0,7,4,6,0,5,0] [] [] t57242 = true := by
  decide +kernel
def t57241 : CertTree := (.dual 30 [(1,p 0x1529492a520e290610828f34518828c2),(2,p 0xa94a495290710830d2c418820c2),(2,p 0x15294914840b1c318818c2),(1,p 0x54a5242108),(9,p 0x5294)] [])
theorem t57241_ok : checkTreeNode 11 72 9 [2,1,0,0,7,4,6,0,5,0] [8] [] t57241 = true := by
  decide +kernel
def t57240 : CertTree := (.branch false t94171 [(2,t94172),(4,t94173),(7,t94174)])
theorem t57240_ok : checkTreeNode 11 72 9 [2,1,0,7,0,4,6,0,5,8] [] [] t57240 = true := by
  dsimp only [t57240, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t94171_ok,t94172_ok,t94173_ok,t94174_ok]
  decide +kernel
def t57239 : CertTree := (.dual 10002 [(833,p 0x54a5245290294722394824418820c2),(834,p 0x2a529229481e314824418820c2)] [])
theorem t57239_ok : checkTreeNode 11 72 9 [2,1,0,7,0,4,6,8,5,0] [] [] t57239 = true := by
  decide +kernel
def t57238 : CertTree := (.dual 9997 [(625,p 0xa94a49529071483094144a0834618830c2),(208,p 0x54a524a948389418420a34618830c2)] [])
theorem t57238_ok : checkTreeNode 11 72 9 [2,1,0,7,8,4,6,0,5,0] [] [] t57238 = true := by
  decide +kernel
def t57237 : CertTree := (.dual 30 [(1,p 0xa94a49529071483111ca40c51852882942),(2,p 0x2a529254a41c420c3c62902946),(2,p 0x2a529229081a2948),(1,p 0x54a524294a),(9,p 0x5294)] [])
theorem t57237_ok : checkTreeNode 11 72 9 [2,1,8,7,0,4,6,0,5,0] [] [] t57237 = true := by
  decide +kernel
def t57236 : CertTree := (.dual 30 [(1,p 0x1529492a520e290622394834518828c2),(2,p 0x1529492a520e21061e31482c418820c2),(2,p 0x2a529229081a29481c318818c2),(1,p 0x54a524294a),(9,p 0x5294)] [])
theorem t57236_ok : checkTreeNode 11 72 9 [2,1,0,7,0,4,6,0,5,0] [8] [] t57236 = true := by
  decide +kernel
def t57235 : CertTree := (.branch false t94167 [(2,t94168),(3,t94169),(6,t94170)])
theorem t57235_ok : checkTreeNode 11 72 9 [2,1,0,0,6,4,0,8,5,7] [] [] t57235 = true := by
  dsimp only [t57235, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t94167_ok,t94168_ok,t94169_ok,t94170_ok]
  decide +kernel
def t57234 : CertTree := (.conflictDup 5 7 8 10)
theorem t57234_ok : checkTreeNode 11 72 9 [2,1,0,0,6,4,8,0,5,7] [] [] t57234 = true := by
  decide +kernel
def t57233 : CertTree := (.branch false t94163 [(2,t94164),(6,t94165),(7,t94166)])
theorem t57233_ok : checkTreeNode 11 72 9 [2,1,0,8,6,4,0,0,5,7] [] [] t57233 = true := by
  dsimp only [t57233, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t94163_ok,t94164_ok,t94165_ok,t94166_ok]
  decide +kernel
def t57232 : CertTree := (.dual 2 [(1,p 0x4c739c2108),(1,p 0x739c2108)] [])
theorem t57232_ok : checkTreeNode 11 72 9 [2,1,8,0,6,4,0,0,5,7] [] [] t57232 = true := by
  decide +kernel
def t57231 : CertTree := (.dual 30 [(1,p 0x55528e610728f34518828c2),(2,p 0x55520e60e728d2c418820c2),(2,p 0x2a78e730b1c318818c2),(1,p 0x739c2108)] [])
theorem t57231_ok : checkTreeNode 11 72 9 [2,1,0,0,6,4,0,0,5,7] [8] [] t57231 = true := by
  decide +kernel
def t57230 : CertTree := (.branch false t94159 [(2,t94160),(3,t94161),(6,t94162)])
theorem t57230_ok : checkTreeNode 11 72 9 [2,1,0,0,6,4,0,7,5,8] [] [] t57230 = true := by
  dsimp only [t57230, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t94159_ok,t94160_ok,t94161_ok,t94162_ok]
  decide +kernel
def t57229 : CertTree := (.conflictDup 5 7 7 9)
theorem t57229_ok : checkTreeNode 11 72 9 [2,1,0,0,6,4,8,7,5,0] [] [] t57229 = true := by
  decide +kernel
def t57228 : CertTree := (.branch false t94155 [(2,t94156),(6,t94157),(9,t94158)])
theorem t57228_ok : checkTreeNode 11 72 9 [2,1,0,8,6,4,0,7,5,0] [] [] t57228 = true := by
  dsimp only [t57228, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t94155_ok,t94156_ok,t94157_ok,t94158_ok]
  decide +kernel
def t57227 : CertTree := (.dual 9996 [(714,p 0xa94a48a520a94730a39478e41862083102),(715,p 0x2a5292),(3571,p 0x5294)] [])
theorem t57227_ok : checkTreeNode 11 72 9 [2,1,8,0,6,4,0,7,5,0] [] [] t57227 = true := by
  decide +kernel
def t57226 : CertTree := (.dual 30 [(1,p 0x15294914a41528e610728f34518828c2),(2,p 0x15294914a41520e60e728d2c418820c2),(2,p 0xa94a48a52078e730b1c318818c2),(1,p 0xa94a48739c2108),(9,p 0x5294)] [])
theorem t57226_ok : checkTreeNode 11 72 9 [2,1,0,0,6,4,0,7,5,0] [8] [] t57226 = true := by
  decide +kernel
def t57225 : CertTree := (.branch false t94151 [(2,t94152),(3,t94153),(7,t94154)])
theorem t57225_ok : checkTreeNode 11 72 9 [2,1,0,0,6,4,7,0,5,8] [] [] t57225 = true := by
  dsimp only [t57225, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t94151_ok,t94152_ok,t94153_ok,t94154_ok]
  decide +kernel
def t57224 : CertTree := (.dual 30 [(1,p 0x54a5245290294714a30f34518828c2),(2,p 0x2a5292294814a38d2c418820c2),(2,p 0x15294914a40b1c318818c2),(1,p 0x54a5242108),(9,p 0x5294)] [])
theorem t57224_ok : checkTreeNode 11 72 9 [2,1,0,0,6,4,7,8,5,0] [] [] t57224 = true := by
  decide +kernel
def t57223 : CertTree := (.dual 9997 [(625,p 0xa94a49529071483094144a0834618830c2),(208,p 0x54a524a948389418420a34618830c2)] [])
theorem t57223_ok : checkTreeNode 11 72 9 [2,1,0,8,6,4,7,0,5,0] [] [] t57223 = true := by
  decide +kernel
def t57222 : CertTree := (.conflictDup 0 3 5 7)
theorem t57222_ok : checkTreeNode 11 72 9 [2,1,8,0,6,4,7,0,5,0] [] [] t57222 = true := by
  decide +kernel
def t57221 : CertTree := (.dual 30 [(1,p 0x1529492a520e290610828f34518828c2),(2,p 0xa94a495290710830d2c418820c2),(2,p 0x15294914840b1c318818c2),(1,p 0x54a5242108),(9,p 0x5294)] [])
theorem t57221_ok : checkTreeNode 11 72 9 [2,1,0,0,6,4,7,0,5,0] [8] [] t57221 = true := by
  decide +kernel
def t57220 : CertTree := (.conflictDup 3 5 8 10)
theorem t57220_ok : checkTreeNode 11 72 9 [2,1,0,7,6,4,0,0,5,8] [] [] t57220 = true := by
  decide +kernel
def t57219 : CertTree := (.conflictDup 3 5 7 9)
theorem t57219_ok : checkTreeNode 11 72 9 [2,1,0,7,6,4,0,8,5,0] [] [] t57219 = true := by
  decide +kernel
def t57218 : CertTree := (.dual 9997 [(625,p 0xa94a49529071483094144a0834618830c2),(208,p 0x54a524a948389418420a34618830c2)] [])
theorem t57218_ok : checkTreeNode 11 72 9 [2,1,0,7,6,4,8,0,5,0] [] [] t57218 = true := by
  decide +kernel
def t57217 : CertTree := (.dual 30 [(1,p 0x1529492aa94730839439c8),(2,p 0xa94a49554839839ca),(2,p 0x54a524a9e39cc),(1,p 0x54a52439ce),(9,p 0x5294)] [])
theorem t57217_ok : checkTreeNode 11 72 9 [2,1,8,7,6,4,0,0,5,0] [] [] t57217 = true := by
  decide +kernel
def t57216 : CertTree := (.dual 30 [(1,p 0x1529492aa94730839439c834518828c2),(2,p 0xa94a49554839839ca2c418820c2),(2,p 0x54a524a9e39cc1c318818c2),(1,p 0x54a52439ce),(9,p 0x5294)] [])
theorem t57216_ok : checkTreeNode 11 72 9 [2,1,0,7,6,4,0,0,5,0] [8] [] t57216 = true := by
  decide +kernel
def t57215 : CertTree := (.branch false t94147 [(2,t94148),(4,t94149),(6,t94150)])
theorem t57215_ok : checkTreeNode 11 72 9 [2,1,0,6,0,4,0,8,5,7] [] [] t57215 = true := by
  dsimp only [t57215, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t94147_ok,t94148_ok,t94149_ok,t94150_ok]
  decide +kernel
def t57214 : CertTree := (.conflictDup 5 7 8 10)
theorem t57214_ok : checkTreeNode 11 72 9 [2,1,0,6,0,4,8,0,5,7] [] [] t57214 = true := by
  decide +kernel
def t57213 : CertTree := (.conflictDup 4 6 8 10)
theorem t57213_ok : checkTreeNode 11 72 9 [2,1,0,6,8,4,0,0,5,7] [] [] t57213 = true := by
  decide +kernel
def t57212 : CertTree := (.dual 1 [(1,p 0x44739c294a)] [])
theorem t57212_ok : checkTreeNode 11 72 9 [2,1,8,6,0,4,0,0,5,7] [] [] t57212 = true := by
  decide +kernel
def t57211 : CertTree := (.dual 30 [(1,p 0x55528e622394834518828c2),(2,p 0x55520e61e31482c418820c2),(2,p 0x54f1ce61a29481c318818c2),(1,p 0x739c294a)] [])
theorem t57211_ok : checkTreeNode 11 72 9 [2,1,0,6,0,4,0,0,5,7] [8] [] t57211 = true := by
  decide +kernel
def t57210 : CertTree := (.branch false t94143 [(2,t94144),(4,t94145),(6,t94146)])
theorem t57210_ok : checkTreeNode 11 72 9 [2,1,0,6,0,4,0,7,5,8] [] [] t57210 = true := by
  dsimp only [t57210, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t94143_ok,t94144_ok,t94145_ok,t94146_ok]
  decide +kernel
def t57209 : CertTree := (.conflictDup 5 7 7 9)
theorem t57209_ok : checkTreeNode 11 72 9 [2,1,0,6,0,4,8,7,5,0] [] [] t57209 = true := by
  decide +kernel
def t57208 : CertTree := (.conflictDup 4 6 7 9)
theorem t57208_ok : checkTreeNode 11 72 9 [2,1,0,6,8,4,0,7,5,0] [] [] t57208 = true := by
  decide +kernel
def t57207 : CertTree := (.dual 30 [(1,p 0xa94a48a520a9473111ca40c51852882942),(2,p 0x2a529229482a41cc3c62902946),(2,p 0x15294914a40f1ce61a2948),(1,p 0xa94a48739c294a),(9,p 0x5294)] [])
theorem t57207_ok : checkTreeNode 11 72 9 [2,1,8,6,0,4,0,7,5,0] [] [] t57207 = true := by
  decide +kernel
def t57206 : CertTree := (.dual 30 [(1,p 0x15294914a41528e622394834518828c2),(2,p 0x15294914a41520e61e31482c418820c2),(2,p 0x15294914a40f1ce61a29481c318818c2),(1,p 0xa94a48739c294a),(9,p 0x5294)] [])
theorem t57206_ok : checkTreeNode 11 72 9 [2,1,0,6,0,4,0,7,5,0] [8] [] t57206 = true := by
  decide +kernel
def t57205 : CertTree := (.branch false t94139 [(2,t94140),(4,t94141),(7,t94142)])
theorem t57205_ok : checkTreeNode 11 72 9 [2,1,0,6,0,4,7,0,5,8] [] [] t57205 = true := by
  dsimp only [t57205, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t94139_ok,t94140_ok,t94141_ok,t94142_ok]
  decide +kernel
def t57204 : CertTree := (.dual 10002 [(833,p 0x54a5245290294722394824418820c2),(834,p 0x2a529229481e314824418820c2)] [])
theorem t57204_ok : checkTreeNode 11 72 9 [2,1,0,6,0,4,7,8,5,0] [] [] t57204 = true := by
  decide +kernel
def t57203 : CertTree := (.dual 9997 [(625,p 0xa94a49529071483094144a0834618830c2),(208,p 0x54a524a948389418420a34618830c2)] [])
theorem t57203_ok : checkTreeNode 11 72 9 [2,1,0,6,8,4,7,0,5,0] [] [] t57203 = true := by
  decide +kernel
def t57202 : CertTree := (.conflictDup 0 3 5 7)
theorem t57202_ok : checkTreeNode 11 72 9 [2,1,8,6,0,4,7,0,5,0] [] [] t57202 = true := by
  decide +kernel
def t57201 : CertTree := (.dual 30 [(1,p 0x1529492a520e290622394834518828c2),(2,p 0x1529492a520e21061e31482c418820c2),(2,p 0x2a529229081a29481c318818c2),(1,p 0x54a524294a),(9,p 0x5294)] [])
theorem t57201_ok : checkTreeNode 11 72 9 [2,1,0,6,0,4,7,0,5,0] [8] [] t57201 = true := by
  decide +kernel
def t57200 : CertTree := (.conflictDup 3 5 8 10)
theorem t57200_ok : checkTreeNode 11 72 9 [2,1,0,6,7,4,0,0,5,8] [] [] t57200 = true := by
  decide +kernel
def t57199 : CertTree := (.conflictDup 3 5 7 9)
theorem t57199_ok : checkTreeNode 11 72 9 [2,1,0,6,7,4,0,8,5,0] [] [] t57199 = true := by
  decide +kernel
def t57198 : CertTree := (.dual 9997 [(625,p 0xa94a49529071483094144a0834618830c2),(208,p 0x54a524a948389418420a34618830c2)] [])
theorem t57198_ok : checkTreeNode 11 72 9 [2,1,0,6,7,4,8,0,5,0] [] [] t57198 = true := by
  decide +kernel
def t57197 : CertTree := (.conflictDup 0 3 4 6)
theorem t57197_ok : checkTreeNode 11 72 9 [2,1,8,6,7,4,0,0,5,0] [] [] t57197 = true := by
  decide +kernel
def t57196 : CertTree := (.dual 30 [(1,p 0x1529492aa94730839439c834518828c2),(2,p 0xa94a49554839839ca2c418820c2),(2,p 0x54a524a9e39cc1c318818c2),(1,p 0x54a52439ce),(9,p 0x5294)] [])
theorem t57196_ok : checkTreeNode 11 72 9 [2,1,0,6,7,4,0,0,5,0] [8] [] t57196 = true := by
  decide +kernel
def t29405 : CertTree := (.branch false t57266 [(2,t57267),(3,t57268),(4,t57269),(6,t57270)])
theorem t29405_ok : checkTreeNode 11 72 8 [2,1,0,0,0,4,0,7,5,6] [] [] t29405 = true := by
  dsimp only [t29405, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t57266_ok,t57267_ok,t57268_ok,t57269_ok,t57270_ok]
  decide +kernel
def t29404 : CertTree := (.conflictDup 5 7 8 10)
theorem t29404_ok : checkTreeNode 11 72 8 [2,1,0,0,0,4,7,0,5,6] [] [] t29404 = true := by
  decide +kernel
def t29403 : CertTree := (.conflictDup 4 6 8 10)
theorem t29403_ok : checkTreeNode 11 72 8 [2,1,0,0,7,4,0,0,5,6] [] [] t29403 = true := by
  decide +kernel
def t29402 : CertTree := (.branch false t57261 [(2,t57262),(4,t57263),(6,t57264),(7,t57265)])
theorem t29402_ok : checkTreeNode 11 72 8 [2,1,0,7,0,4,0,0,5,6] [] [] t29402 = true := by
  dsimp only [t29402, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t57261_ok,t57262_ok,t57263_ok,t57264_ok,t57265_ok]
  decide +kernel
def t29401 : CertTree := (.dual 1 [(1,p 0x111ce7162108)] [])
theorem t29401_ok : checkTreeNode 11 72 8 [2,1,7,0,0,4,0,0,5,6] [] [] t29401 = true := by
  decide +kernel
def t29400 : CertTree := (.dual 30 [(1,p 0xaaa51cc44f34518828c2),(2,p 0xaaa41cc3cd2c418820c2),(2,p 0xa9e39cc34b1c318818c2),(1,p 0x1ce7162108)] [])
theorem t29400_ok : checkTreeNode 11 72 8 [2,1,0,0,0,4,0,0,5,6] [7] [] t29400 = true := by
  decide +kernel
def t29399 : CertTree := (.branch false t57256 [(2,t57257),(3,t57258),(4,t57259),(6,t57260)])
theorem t29399_ok : checkTreeNode 11 72 8 [2,1,0,0,0,4,0,6,5,7] [] [] t29399 = true := by
  dsimp only [t29399, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t57256_ok,t57257_ok,t57258_ok,t57259_ok,t57260_ok]
  decide +kernel
def t29398 : CertTree := (.conflictDup 5 7 7 9)
theorem t29398_ok : checkTreeNode 11 72 8 [2,1,0,0,0,4,7,6,5,0] [] [] t29398 = true := by
  decide +kernel
def t29397 : CertTree := (.conflictDup 4 6 7 9)
theorem t29397_ok : checkTreeNode 11 72 8 [2,1,0,0,7,4,0,6,5,0] [] [] t29397 = true := by
  decide +kernel
def t29396 : CertTree := (.branch false t57251 [(2,t57252),(4,t57253),(6,t57254),(9,t57255)])
theorem t29396_ok : checkTreeNode 11 72 8 [2,1,0,7,0,4,0,6,5,0] [] [] t29396 = true := by
  dsimp only [t29396, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t57251_ok,t57252_ok,t57253_ok,t57254_ok,t57255_ok]
  decide +kernel
def t29395 : CertTree := (.dual 8 [(1,p 0x15294914a41324e61a68841842082102),(2,p 0x2a52921ce71a2108),(1,p 0x5294)] [])
theorem t29395_ok : checkTreeNode 11 72 8 [2,1,7,0,0,4,0,6,5,0] [] [] t29395 = true := by
  decide +kernel
def t29394 : CertTree := (.dual 30 [(1,p 0x2a529229482a51cc44f34518828c2),(2,p 0x2a529229482a41cc3cd2c418820c2),(2,p 0x2a529229481e39cc34b1c318818c2),(1,p 0x2a52921ce7162108),(9,p 0x5294)] [])
theorem t29394_ok : checkTreeNode 11 72 8 [2,1,0,0,0,4,0,6,5,0] [7] [] t29394 = true := by
  decide +kernel
def t29393 : CertTree := (.branch false t57246 [(2,t57247),(3,t57248),(4,t57249),(7,t57250)])
theorem t29393_ok : checkTreeNode 11 72 8 [2,1,0,0,0,4,6,0,5,7] [] [] t29393 = true := by
  dsimp only [t29393, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t57246_ok,t57247_ok,t57248_ok,t57249_ok,t57250_ok]
  decide +kernel
def t29392 : CertTree := (.dual 3 [(1,p 0x54a524529034b1c318818c2)] [])
theorem t29392_ok : checkTreeNode 11 72 8 [2,1,0,0,0,4,6,7,5,0] [] [] t29392 = true := by
  decide +kernel
def t29391 : CertTree := (.branch false t57241 [(2,t57242),(3,t57243),(7,t57244),(9,t57245)])
theorem t29391_ok : checkTreeNode 11 72 8 [2,1,0,0,7,4,6,0,5,0] [] [] t29391 = true := by
  dsimp only [t29391, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t57241_ok,t57242_ok,t57243_ok,t57244_ok,t57245_ok]
  decide +kernel
def t29390 : CertTree := (.branch false t57236 [(2,t57237),(4,t57238),(7,t57239),(9,t57240)])
theorem t29390_ok : checkTreeNode 11 72 8 [2,1,0,7,0,4,6,0,5,0] [] [] t29390 = true := by
  dsimp only [t29390, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t57236_ok,t57237_ok,t57238_ok,t57239_ok,t57240_ok]
  decide +kernel
def t29389 : CertTree := (.conflictDup 0 3 5 7)
theorem t29389_ok : checkTreeNode 11 72 8 [2,1,7,0,0,4,6,0,5,0] [] [] t29389 = true := by
  decide +kernel
def t29388 : CertTree := (.dual 30 [(1,p 0x2a529254a41c520c44f34518828c2),(2,p 0x2a529254a41c420c3cd2c418820c2),(2,p 0x54a524521034b1c318818c2),(1,p 0x152949162108),(9,p 0x5294)] [])
theorem t29388_ok : checkTreeNode 11 72 8 [2,1,0,0,0,4,6,0,5,0] [7] [] t29388 = true := by
  decide +kernel
def t29387 : CertTree := (.branch false t57231 [(2,t57232),(3,t57233),(6,t57234),(7,t57235)])
theorem t29387_ok : checkTreeNode 11 72 8 [2,1,0,0,6,4,0,0,5,7] [] [] t29387 = true := by
  dsimp only [t29387, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t57231_ok,t57232_ok,t57233_ok,t57234_ok,t57235_ok]
  decide +kernel
def t29386 : CertTree := (.branch false t57226 [(2,t57227),(3,t57228),(6,t57229),(9,t57230)])
theorem t29386_ok : checkTreeNode 11 72 8 [2,1,0,0,6,4,0,7,5,0] [] [] t29386 = true := by
  dsimp only [t29386, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t57226_ok,t57227_ok,t57228_ok,t57229_ok,t57230_ok]
  decide +kernel
def t29385 : CertTree := (.branch false t57221 [(2,t57222),(3,t57223),(7,t57224),(9,t57225)])
theorem t29385_ok : checkTreeNode 11 72 8 [2,1,0,0,6,4,7,0,5,0] [] [] t29385 = true := by
  dsimp only [t29385, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t57221_ok,t57222_ok,t57223_ok,t57224_ok,t57225_ok]
  decide +kernel
def t29384 : CertTree := (.branch false t57216 [(2,t57217),(6,t57218),(7,t57219),(9,t57220)])
theorem t29384_ok : checkTreeNode 11 72 8 [2,1,0,7,6,4,0,0,5,0] [] [] t29384 = true := by
  dsimp only [t29384, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t57216_ok,t57217_ok,t57218_ok,t57219_ok,t57220_ok]
  decide +kernel
def t29383 : CertTree := (.conflictDup 0 3 4 6)
theorem t29383_ok : checkTreeNode 11 72 8 [2,1,7,0,6,4,0,0,5,0] [] [] t29383 = true := by
  decide +kernel
def t29382 : CertTree := (.dual 30 [(1,p 0x2a529255528e610728f34518828c2),(2,p 0x2a529255520e60e728d2c418820c2),(2,p 0x1529492a78e730b1c318818c2),(1,p 0xa94a48739c2108),(9,p 0x5294)] [])
theorem t29382_ok : checkTreeNode 11 72 8 [2,1,0,0,6,4,0,0,5,0] [7] [] t29382 = true := by
  decide +kernel
def t29381 : CertTree := (.branch false t57211 [(2,t57212),(4,t57213),(6,t57214),(7,t57215)])
theorem t29381_ok : checkTreeNode 11 72 8 [2,1,0,6,0,4,0,0,5,7] [] [] t29381 = true := by
  dsimp only [t29381, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t57211_ok,t57212_ok,t57213_ok,t57214_ok,t57215_ok]
  decide +kernel
def t29380 : CertTree := (.branch false t57206 [(2,t57207),(4,t57208),(6,t57209),(9,t57210)])
theorem t29380_ok : checkTreeNode 11 72 8 [2,1,0,6,0,4,0,7,5,0] [] [] t29380 = true := by
  dsimp only [t29380, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t57206_ok,t57207_ok,t57208_ok,t57209_ok,t57210_ok]
  decide +kernel
def t29379 : CertTree := (.branch false t57201 [(2,t57202),(4,t57203),(7,t57204),(9,t57205)])
theorem t29379_ok : checkTreeNode 11 72 8 [2,1,0,6,0,4,7,0,5,0] [] [] t29379 = true := by
  dsimp only [t29379, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t57201_ok,t57202_ok,t57203_ok,t57204_ok,t57205_ok]
  decide +kernel
def t29378 : CertTree := (.branch false t57196 [(2,t57197),(6,t57198),(7,t57199),(9,t57200)])
theorem t29378_ok : checkTreeNode 11 72 8 [2,1,0,6,7,4,0,0,5,0] [] [] t29378 = true := by
  dsimp only [t29378, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t57196_ok,t57197_ok,t57198_ok,t57199_ok,t57200_ok]
  decide +kernel
def t29377 : CertTree := (.dual 10000 [(385,p 0x1529492aa92730f1ca40e51852882942),(1153,p 0x54a524aa641cc3462902946),(385,p 0xa52839ce),(4615,p 0x5294)] [])
theorem t29377_ok : checkTreeNode 11 72 8 [2,1,7,6,0,4,0,0,5,0] [] [] t29377 = true := by
  decide +kernel
def t29376 : CertTree := (.dual 30 [(1,p 0x2a529255528e622394834518828c2),(2,p 0x2a529255520e61e31482c418820c2),(2,p 0x2a529254f1ce61a29481c318818c2),(1,p 0xa94a48739c294a),(9,p 0x5294)] [])
theorem t29376_ok : checkTreeNode 11 72 8 [2,1,0,6,0,4,0,0,5,0] [7] [] t29376 = true := by
  decide +kernel
def t12206 : CertTree := (.branch false t29400 [(2,t29401),(3,t29402),(4,t29403),(6,t29404),(7,t29405)])
theorem t12206_ok : checkTreeNode 11 72 7 [2,1,0,0,0,4,0,0,5,6] [] [] t12206 = true := by
  dsimp only [t12206, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t29400_ok,t29401_ok,t29402_ok,t29403_ok,t29404_ok,t29405_ok]
  decide +kernel
def t12205 : CertTree := (.branch false t29394 [(2,t29395),(3,t29396),(4,t29397),(6,t29398),(9,t29399)])
theorem t12205_ok : checkTreeNode 11 72 7 [2,1,0,0,0,4,0,6,5,0] [] [] t12205 = true := by
  dsimp only [t12205, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t29394_ok,t29395_ok,t29396_ok,t29397_ok,t29398_ok,t29399_ok]
  decide +kernel
def t12204 : CertTree := (.branch false t29388 [(2,t29389),(3,t29390),(4,t29391),(7,t29392),(9,t29393)])
theorem t12204_ok : checkTreeNode 11 72 7 [2,1,0,0,0,4,6,0,5,0] [] [] t12204 = true := by
  dsimp only [t12204, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t29388_ok,t29389_ok,t29390_ok,t29391_ok,t29392_ok,t29393_ok]
  decide +kernel
def t12203 : CertTree := (.branch false t29382 [(2,t29383),(3,t29384),(6,t29385),(7,t29386),(9,t29387)])
theorem t12203_ok : checkTreeNode 11 72 7 [2,1,0,0,6,4,0,0,5,0] [] [] t12203 = true := by
  dsimp only [t12203, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t29382_ok,t29383_ok,t29384_ok,t29385_ok,t29386_ok,t29387_ok]
  decide +kernel
def t12202 : CertTree := (.branch false t29376 [(2,t29377),(4,t29378),(6,t29379),(7,t29380),(9,t29381)])
theorem t12202_ok : checkTreeNode 11 72 7 [2,1,0,6,0,4,0,0,5,0] [] [] t12202 = true := by
  dsimp only [t12202, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t29376_ok,t29377_ok,t29378_ok,t29379_ok,t29380_ok,t29381_ok]
  decide +kernel
def t12201 : CertTree := (.dual 4 [(1,p 0xa94a4933c73986962106),(1,p 0x2a52924cf1ce6162108)] [])
theorem t12201_ok : checkTreeNode 11 72 7 [2,1,6,0,0,4,0,0,5,0] [] [] t12201 = true := by
  decide +kernel
def t12200 : CertTree := (.dual 30 [(1,p 0x54a524aaa51cc44f34518828c2),(2,p 0x54a524aaa41cc3cd2c418820c2),(2,p 0x54a524a9e39cc34b1c318818c2),(1,p 0x2a52921ce7162108),(9,p 0x5294)] [])
theorem t12200_ok : checkTreeNode 11 72 7 [2,1,0,0,0,4,0,0,5,0] [6] [] t12200 = true := by
  decide +kernel
def t3827 : CertTree := (.dual 8 [(1,p 0x55554841c79a58a41842082102),(1,p 0x1555121071e6922106),(2,p 0x55321081a294a),(1,p 0x5294)] [])
theorem t3827_ok : checkTreeNode 11 72 6 [2,1,5,0,0,0,4,0,0,0] [] [] t3827 = true := by
  decide +kernel
def t3826 : CertTree := (.dual 30 [(1,p 0xaaaa94839544f34518828c2),(2,p 0xaaaa9483913cd2c418820c2),(2,p 0x2aa94840f34b1c318818c2),(1,p 0x54a4a46962108),(9,p 0x5294)] [])
theorem t3826_ok : checkTreeNode 11 72 6 [2,1,0,0,0,0,4,0,0,0] [5] [] t3826 = true := by
  decide +kernel
def t3824 : CertTree := (.branch false t12200 [(2,t12201),(3,t12202),(4,t12203),(6,t12204),(7,t12205),(9,t12206)])
theorem t3824_ok : checkTreeNode 11 72 6 [2,1,0,0,0,4,0,0,5,0] [] [] t3824 = true := by
  dsimp only [t3824, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t12200_ok,t12201_ok,t12202_ok,t12203_ok,t12204_ok,t12205_ok,t12206_ok]
  decide +kernel
end Pure11L72
