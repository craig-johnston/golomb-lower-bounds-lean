import Pure11L72C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000

namespace Pure11L72
open LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge
open LeapsInBounds.Golomb
def t229467 : CertTree := (.conflictDup 2 4 7 10)
theorem t229467_ok : checkTreeNode 11 72 17 [4,1,16,7,6,2,10,9,11,3] [] [] t229467 = true := by
  decide +kernel
def t229466 : CertTree := (.dual 30 [(1,p 0x34518828c2),(2,p 0x2c418820c2),(2,p 0x1c318818c2)] [])
theorem t229466_ok : checkTreeNode 11 72 17 [4,1,0,7,6,2,10,9,11,3] [16] [] t229466 = true := by
  decide +kernel
def t227625 : CertTree := (.branch false t229466 [(2,t229467)])
theorem t227625_ok : checkTreeNode 11 72 16 [4,1,0,7,6,2,10,9,11,3] [] [] t227625 = true := by
  dsimp only [t227625, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t229466_ok,t229467_ok]
  decide +kernel
def t224193 : CertTree := (.advance 3 6 t227625)
theorem t224193_ok : checkTreeNode 11 72 15 [4,1,0,7,6,2,10,9,11,3] [] [] t224193 = true := by
  dsimp only [t224193, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t227625_ok]
  decide +kernel
def t224192 : CertTree := (.conflictDup 1 4 7 9)
theorem t224192_ok : checkTreeNode 11 72 15 [4,1,14,6,10,2,7,13,8,3] [] [] t224192 = true := by
  decide +kernel
def t224191 : CertTree := (.dual 30 [(1,p 0x34518828c2),(2,p 0x2c418820c2),(2,p 0x1c318818c2)] [])
theorem t224191_ok : checkTreeNode 11 72 15 [4,1,0,6,10,2,7,13,8,3] [14] [] t224191 = true := by
  decide +kernel
def t224190 : CertTree := (.conflictDup 3 7 7 10)
theorem t224190_ok : checkTreeNode 11 72 15 [4,1,0,6,7,2,10,14,8,3] [] [] t224190 = true := by
  decide +kernel
def t224189 : CertTree := (.conflictDup 0 3 4 7)
theorem t224189_ok : checkTreeNode 11 72 15 [4,1,14,6,7,2,10,0,8,3] [] [] t224189 = true := by
  decide +kernel
def t224188 : CertTree := (.dual 30 [(1,p 0xa94838a418420a34518828c2),(2,p 0x54a41c420c2c418820c2),(2,p 0x52101c318818c2)] [])
theorem t224188_ok : checkTreeNode 11 72 15 [4,1,0,6,7,2,10,0,8,3] [14] [] t224188 = true := by
  decide +kernel
def t216154 : CertTree := (.conflictDup 3 5 7 9)
theorem t216154_ok : checkTreeNode 11 72 14 [4,1,0,13,6,2,9,12,7,3] [] [] t216154 = true := by
  decide +kernel
def t216153 : CertTree := (.dual 1 [(1,p 0x2108)] [])
theorem t216153_ok : checkTreeNode 11 72 14 [4,1,13,0,6,2,9,12,7,3] [] [] t216153 = true := by
  decide +kernel
def t216152 : CertTree := (.dual 30 [(1,p 0xf34518828c2),(2,p 0xd2c418820c2),(2,p 0xb1c318818c2),(1,p 0x2108)] [])
theorem t216152_ok : checkTreeNode 11 72 14 [4,1,0,0,6,2,9,12,7,3] [13] [] t216152 = true := by
  decide +kernel
def t216151 : CertTree := (.conflictDup 3 6 7 9)
theorem t216151_ok : checkTreeNode 11 72 14 [4,1,0,12,6,2,9,13,7,3] [] [] t216151 = true := by
  decide +kernel
def t216150 : CertTree := (.conflictDup 0 3 3 5)
theorem t216150_ok : checkTreeNode 11 72 14 [4,1,13,12,6,2,9,0,7,3] [] [] t216150 = true := by
  decide +kernel
def t216149 : CertTree := (.dual 1 [(1,p 0x4210)] [])
theorem t216149_ok : checkTreeNode 11 72 14 [4,1,0,12,6,2,9,0,7,3] [13] [] t216149 = true := by
  decide +kernel
def t216148 : CertTree := (.conflictDup 0 3 7 9)
theorem t216148_ok : checkTreeNode 11 72 14 [4,1,13,9,6,2,12,11,7,3] [] [] t216148 = true := by
  decide +kernel
def t216147 : CertTree := (.dual 4 [(1,p 0x24318818c2)] [])
theorem t216147_ok : checkTreeNode 11 72 14 [4,1,0,9,6,2,12,11,7,3] [13] [] t216147 = true := by
  decide +kernel
def t216146 : CertTree := (.conflictDup 2 4 7 9)
theorem t216146_ok : checkTreeNode 11 72 14 [4,1,11,9,6,2,0,13,7,3] [] [] t216146 = true := by
  decide +kernel
def t216145 : CertTree := (.conflictDup 3 5 5 7)
theorem t216145_ok : checkTreeNode 11 72 14 [4,1,11,9,6,2,13,0,7,3] [] [] t216145 = true := by
  decide +kernel
def t216144 : CertTree := (.dual 30 [(1,p 0x2aa94730839439c8),(2,p 0x1554839839ca),(2,p 0xa9e39cc),(1,p 0x39ce)] [])
theorem t216144_ok : checkTreeNode 11 72 14 [4,1,11,9,6,2,0,0,7,3] [13] [] t216144 = true := by
  decide +kernel
def t216143 : CertTree := (.conflictDup 0 3 5 7)
theorem t216143_ok : checkTreeNode 11 72 14 [4,1,10,0,6,2,13,7,9,3] [] [] t216143 = true := by
  decide +kernel
def t216142 : CertTree := (.conflictDup 3 5 7 10)
theorem t216142_ok : checkTreeNode 11 72 14 [4,1,10,13,6,2,0,7,9,3] [] [] t216142 = true := by
  decide +kernel
def t216141 : CertTree := (.dual 2 [(1,p 0x3c73982908)] [])
theorem t216141_ok : checkTreeNode 11 72 14 [4,1,10,0,6,2,0,7,9,3] [13] [] t216141 = true := by
  decide +kernel
def t216140 : CertTree := (.conflictDup 1 3 8 10)
theorem t216140_ok : checkTreeNode 11 72 14 [4,1,13,12,6,2,7,10,11,3] [] [] t216140 = true := by
  decide +kernel
def t216139 : CertTree := (.dual 30 [(1,p 0x34518828c2),(2,p 0x2c418820c2),(2,p 0x1c318818c2)] [])
theorem t216139_ok : checkTreeNode 11 72 14 [4,1,0,12,6,2,7,10,11,3] [13] [] t216139 = true := by
  decide +kernel
def t216138 : CertTree := (.advance 8 10 t224193)
theorem t216138_ok : checkTreeNode 11 72 14 [4,1,0,7,6,2,10,9,11,3] [] [] t216138 = true := by
  dsimp only [t216138, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t224193_ok]
  decide +kernel
def t216137 : CertTree := (.branch false t224191 [(2,t224192)])
theorem t216137_ok : checkTreeNode 11 72 14 [4,1,0,6,10,2,7,13,8,3] [] [] t216137 = true := by
  dsimp only [t216137, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t224191_ok,t224192_ok]
  decide +kernel
def t216136 : CertTree := (.conflictDup 2 4 4 7)
theorem t216136_ok : checkTreeNode 11 72 14 [4,1,13,6,10,2,7,0,8,3] [] [] t216136 = true := by
  decide +kernel
def t216135 : CertTree := (.dual 30 [(1,p 0xa94838a418420a34518828c2),(2,p 0x54a41c420c2c418820c2),(2,p 0x52101c318818c2)] [])
theorem t216135_ok : checkTreeNode 11 72 14 [4,1,0,6,10,2,7,0,8,3] [13] [] t216135 = true := by
  decide +kernel
def t216134 : CertTree := (.branch false t224188 [(2,t224189),(7,t224190)])
theorem t216134_ok : checkTreeNode 11 72 14 [4,1,0,6,7,2,10,0,8,3] [] [] t216134 = true := by
  dsimp only [t216134, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t224188_ok,t224189_ok,t224190_ok]
  decide +kernel
def t199692 : CertTree := (.branch false t216152 [(2,t216153),(3,t216154)])
theorem t199692_ok : checkTreeNode 11 72 13 [4,1,0,0,6,2,9,12,7,3] [] [] t199692 = true := by
  dsimp only [t199692, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t216152_ok,t216153_ok,t216154_ok]
  decide +kernel
def t199691 : CertTree := (.branch false t216149 [(2,t216150),(7,t216151)])
theorem t199691_ok : checkTreeNode 11 72 13 [4,1,0,12,6,2,9,0,7,3] [] [] t199691 = true := by
  dsimp only [t199691, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t216149_ok,t216150_ok,t216151_ok]
  decide +kernel
def t199690 : CertTree := (.conflictDup 0 3 4 7)
theorem t199690_ok : checkTreeNode 11 72 13 [4,1,12,0,6,2,9,0,7,3] [] [] t199690 = true := by
  decide +kernel
def t199689 : CertTree := (.dual 2 [(1,p 0x48e18c4)] [])
theorem t199689_ok : checkTreeNode 11 72 13 [4,1,0,0,6,2,9,0,7,3] [12] [] t199689 = true := by
  decide +kernel
def t199688 : CertTree := (.branch false t216147 [(2,t216148)])
theorem t199688_ok : checkTreeNode 11 72 13 [4,1,0,9,6,2,12,11,7,3] [] [] t199688 = true := by
  dsimp only [t199688, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t216147_ok,t216148_ok]
  decide +kernel
def t199687 : CertTree := (.conflictDup 2 4 7 10)
theorem t199687_ok : checkTreeNode 11 72 13 [4,1,12,9,6,2,0,11,7,3] [] [] t199687 = true := by
  decide +kernel
def t199686 : CertTree := (.dual 9997 [(833,p 0xa90730839439c834618830c2),(2500,p 0x39ce)] [])
theorem t199686_ok : checkTreeNode 11 72 13 [4,1,0,9,6,2,0,11,7,3] [12] [] t199686 = true := by
  decide +kernel
def t199685 : CertTree := (.conflictDup 4 7 7 9)
theorem t199685_ok : checkTreeNode 11 72 13 [4,1,0,9,6,2,11,12,7,3] [] [] t199685 = true := by
  decide +kernel
def t199684 : CertTree := (.conflictDup 1 3 5 7)
theorem t199684_ok : checkTreeNode 11 72 13 [4,1,12,9,6,2,11,0,7,3] [] [] t199684 = true := by
  decide +kernel
def t199683 : CertTree := (.dual 30 [(1,p 0xa94838a418420a34518828c2),(2,p 0x54a41c420c2c418820c2),(2,p 0x52101c318818c2)] [])
theorem t199683_ok : checkTreeNode 11 72 13 [4,1,0,9,6,2,11,0,7,3] [12] [] t199683 = true := by
  decide +kernel
def t199682 : CertTree := (.branch false t216144 [(6,t216145),(7,t216146)])
theorem t199682_ok : checkTreeNode 11 72 13 [4,1,11,9,6,2,0,0,7,3] [] [] t199682 = true := by
  dsimp only [t199682, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t216144_ok,t216145_ok,t216146_ok]
  decide +kernel
def t199681 : CertTree := (.branch false t216141 [(3,t216142),(6,t216143)])
theorem t199681_ok : checkTreeNode 11 72 13 [4,1,10,0,6,2,0,7,9,3] [] [] t199681 = true := by
  dsimp only [t199681, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t216141_ok,t216142_ok,t216143_ok]
  decide +kernel
def t199680 : CertTree := (.conflictDup 4 7 7 9)
theorem t199680_ok : checkTreeNode 11 72 13 [4,1,9,0,6,2,11,7,12,3] [] [] t199680 = true := by
  decide +kernel
def t199679 : CertTree := (.conflictDup 3 5 6 8)
theorem t199679_ok : checkTreeNode 11 72 13 [4,1,9,12,6,2,11,7,0,3] [] [] t199679 = true := by
  decide +kernel
def t199678 : CertTree := (.dual 30 [(1,p 0x15292814938a49878c41852082902),(2,p 0xa94940a49c68a41842082102),(2,p 0x54a4a02908),(1,p 0xa4a42108)] [])
theorem t199678_ok : checkTreeNode 11 72 13 [4,1,9,0,6,2,11,7,0,3] [12] [] t199678 = true := by
  decide +kernel
def t199677 : CertTree := (.conflictDup 3 6 7 9)
theorem t199677_ok : checkTreeNode 11 72 13 [4,1,9,11,6,2,0,7,12,3] [] [] t199677 = true := by
  decide +kernel
def t199676 : CertTree := (.conflictDup 3 6 6 8)
theorem t199676_ok : checkTreeNode 11 72 13 [4,1,9,11,6,2,12,7,0,3] [] [] t199676 = true := by
  decide +kernel
def t199675 : CertTree := (.dual 30 [(1,p 0x54a4a0a94730839439c8),(2,p 0x2a525054839839ca),(2,p 0x1529281e39cc),(1,p 0xa4a439ce)] [])
theorem t199675_ok : checkTreeNode 11 72 13 [4,1,9,11,6,2,0,7,0,3] [12] [] t199675 = true := by
  decide +kernel
def t199674 : CertTree := (.conflictDup 3 5 6 8)
theorem t199674_ok : checkTreeNode 11 72 13 [4,1,0,12,6,2,7,11,10,3] [] [] t199674 = true := by
  decide +kernel
def t199673 : CertTree := (.conflictDup 1 3 8 10)
theorem t199673_ok : checkTreeNode 11 72 13 [4,1,12,0,6,2,7,11,10,3] [] [] t199673 = true := by
  decide +kernel
def t199672 : CertTree := (.dual 30 [(1,p 0xf34518828c2),(2,p 0xd2c418820c2),(2,p 0xb1c318818c2),(1,p 0x2108)] [])
theorem t199672_ok : checkTreeNode 11 72 13 [4,1,0,0,6,2,7,11,10,3] [12] [] t199672 = true := by
  decide +kernel
def t199671 : CertTree := (.conflictDup 3 6 6 8)
theorem t199671_ok : checkTreeNode 11 72 13 [4,1,0,11,6,2,7,12,10,3] [] [] t199671 = true := by
  decide +kernel
def t199670 : CertTree := (.conflictDup 1 3 8 10)
theorem t199670_ok : checkTreeNode 11 72 13 [4,1,12,11,6,2,7,0,10,3] [] [] t199670 = true := by
  decide +kernel
def t199669 : CertTree := (.dual 30 [(1,p 0xa94838a418420a34518828c2),(2,p 0x54a41c420c2c418820c2),(2,p 0x52101c318818c2)] [])
theorem t199669_ok : checkTreeNode 11 72 13 [4,1,0,11,6,2,7,0,10,3] [12] [] t199669 = true := by
  decide +kernel
def t199668 : CertTree := (.branch false t216139 [(2,t216140)])
theorem t199668_ok : checkTreeNode 11 72 13 [4,1,0,12,6,2,7,10,11,3] [] [] t199668 = true := by
  dsimp only [t199668, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t216139_ok,t216140_ok]
  decide +kernel
def t199667 : CertTree := (.conflictDup 0 3 6 8)
theorem t199667_ok : checkTreeNode 11 72 13 [4,1,12,0,6,2,7,10,11,3] [] [] t199667 = true := by
  decide +kernel
def t199666 : CertTree := (.dual 30 [(1,p 0xf34518828c2),(2,p 0xd2c418820c2),(2,p 0xb1c318818c2),(1,p 0x2108)] [])
theorem t199666_ok : checkTreeNode 11 72 13 [4,1,0,0,6,2,7,10,11,3] [12] [] t199666 = true := by
  decide +kernel
def t199665 : CertTree := (.advance 3 5 t216138)
theorem t199665_ok : checkTreeNode 11 72 13 [4,1,0,7,6,2,10,9,11,3] [] [] t199665 = true := by
  dsimp only [t199665, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t216138_ok]
  decide +kernel
def t199664 : CertTree := (.conflictDup 3 5 7 10)
theorem t199664_ok : checkTreeNode 11 72 13 [4,1,0,6,12,2,9,8,7,3] [] [] t199664 = true := by
  decide +kernel
def t199663 : CertTree := (.conflictDup 2 4 7 10)
theorem t199663_ok : checkTreeNode 11 72 13 [4,1,12,6,0,2,9,8,7,3] [] [] t199663 = true := by
  decide +kernel
def t199662 : CertTree := (.dual 30 [(1,p 0x22394834518828c2),(2,p 0x1e31482c418820c2),(2,p 0x1a29481c318818c2),(1,p 0x294a)] [])
theorem t199662_ok : checkTreeNode 11 72 13 [4,1,0,6,0,2,9,8,7,3] [12] [] t199662 = true := by
  decide +kernel
def t199661 : CertTree := (.conflictDup 4 7 7 10)
theorem t199661_ok : checkTreeNode 11 72 13 [4,1,0,6,12,2,7,10,8,3] [] [] t199661 = true := by
  decide +kernel
def t199660 : CertTree := (.conflictDup 2 4 7 9)
theorem t199660_ok : checkTreeNode 11 72 13 [4,1,12,6,0,2,7,10,8,3] [] [] t199660 = true := by
  decide +kernel
def t199659 : CertTree := (.dual 30 [(1,p 0x22394834518828c2),(2,p 0x1e31482c418820c2),(2,p 0x1a29481c318818c2),(1,p 0x294a)] [])
theorem t199659_ok : checkTreeNode 11 72 13 [4,1,0,6,0,2,7,10,8,3] [12] [] t199659 = true := by
  decide +kernel
def t199658 : CertTree := (.branch false t216135 [(2,t216136),(7,t216137)])
theorem t199658_ok : checkTreeNode 11 72 13 [4,1,0,6,10,2,7,0,8,3] [] [] t199658 = true := by
  dsimp only [t199658, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t216135_ok,t216136_ok,t216137_ok]
  decide +kernel
def t199657 : CertTree := (.conflictDup 4 7 7 10)
theorem t199657_ok : checkTreeNode 11 72 13 [4,1,0,6,7,2,12,10,8,3] [] [] t199657 = true := by
  decide +kernel
def t199656 : CertTree := (.conflictDup 2 4 7 9)
theorem t199656_ok : checkTreeNode 11 72 13 [4,1,12,6,7,2,0,10,8,3] [] [] t199656 = true := by
  decide +kernel
def t199655 : CertTree := (.dual 9997 [(833,p 0xa90730839439c834618830c2),(2500,p 0x39ce)] [])
theorem t199655_ok : checkTreeNode 11 72 13 [4,1,0,6,7,2,0,10,8,3] [12] [] t199655 = true := by
  decide +kernel
def t199654 : CertTree := (.advance 3 5 t216134)
theorem t199654_ok : checkTreeNode 11 72 13 [4,1,0,6,7,2,10,0,8,3] [] [] t199654 = true := by
  dsimp only [t199654, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t216134_ok]
  decide +kernel
def t172454 : CertTree := (.conflictDup 4 7 7 10)
theorem t172454_ok : checkTreeNode 11 72 12 [4,1,0,0,6,2,11,9,7,3] [] [] t172454 = true := by
  decide +kernel
def t172453 : CertTree := (.conflictDup 3 6 7 10)
theorem t172453_ok : checkTreeNode 11 72 12 [4,1,0,11,6,2,0,9,7,3] [] [] t172453 = true := by
  decide +kernel
def t172452 : CertTree := (.conflictDup 0 3 7 9)
theorem t172452_ok : checkTreeNode 11 72 12 [4,1,11,0,6,2,0,9,7,3] [] [] t172452 = true := by
  decide +kernel
def t172451 : CertTree := (.dual 9997 [(571,p 0x1528e614728f34618830c2),(858,p 0xf1ce60e728d1c318818c2),(285,p 0xe18c4)] [])
theorem t172451_ok : checkTreeNode 11 72 12 [4,1,0,0,6,2,0,9,7,3] [11] [] t172451 = true := by
  decide +kernel
def t172450 : CertTree := (.branch false t199689 [(2,t199690),(3,t199691),(7,t199692)])
theorem t172450_ok : checkTreeNode 11 72 12 [4,1,0,0,6,2,9,0,7,3] [] [] t172450 = true := by
  dsimp only [t172450, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t199689_ok,t199690_ok,t199691_ok,t199692_ok]
  decide +kernel
def t172449 : CertTree := (.branch false t199686 [(2,t199687),(6,t199688)])
theorem t172449_ok : checkTreeNode 11 72 12 [4,1,0,9,6,2,0,11,7,3] [] [] t172449 = true := by
  dsimp only [t172449, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t199686_ok,t199687_ok,t199688_ok]
  decide +kernel
def t172448 : CertTree := (.branch false t199683 [(2,t199684),(7,t199685)])
theorem t172448_ok : checkTreeNode 11 72 12 [4,1,0,9,6,2,11,0,7,3] [] [] t172448 = true := by
  dsimp only [t172448, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t199683_ok,t199684_ok,t199685_ok]
  decide +kernel
def t172447 : CertTree := (.advance 1 3 t199682)
theorem t172447_ok : checkTreeNode 11 72 12 [4,1,11,9,6,2,0,0,7,3] [] [] t172447 = true := by
  dsimp only [t172447, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t199682_ok]
  decide +kernel
def t172446 : CertTree := (.dual 5 [(1,p 0x153c739839ca24318818c2),(1,p 0x113c739818c6)] [])
theorem t172446_ok : checkTreeNode 11 72 12 [4,1,0,9,6,2,0,0,7,3] [11] [] t172446 = true := by
  decide +kernel
def t172445 : CertTree := (.advance 8 10 t199681)
theorem t172445_ok : checkTreeNode 11 72 12 [4,1,10,0,6,2,0,7,9,3] [] [] t172445 = true := by
  dsimp only [t172445, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t199681_ok]
  decide +kernel
def t172444 : CertTree := (.conflictDup 0 3 8 10)
theorem t172444_ok : checkTreeNode 11 72 12 [4,1,9,0,6,2,0,7,11,3] [] [] t172444 = true := by
  decide +kernel
def t172443 : CertTree := (.branch false t199678 [(3,t199679),(8,t199680)])
theorem t172443_ok : checkTreeNode 11 72 12 [4,1,9,0,6,2,11,7,0,3] [] [] t172443 = true := by
  dsimp only [t172443, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t199678_ok,t199679_ok,t199680_ok]
  decide +kernel
def t172442 : CertTree := (.branch false t199675 [(6,t199676),(8,t199677)])
theorem t172442_ok : checkTreeNode 11 72 12 [4,1,9,11,6,2,0,7,0,3] [] [] t172442 = true := by
  dsimp only [t172442, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t199675_ok,t199676_ok,t199677_ok]
  decide +kernel
def t172441 : CertTree := (.dual 30 [(1,p 0x54a4a0a94730839478c41852082902),(2,p 0x54a4a0a90730739468a41842082102),(2,p 0x2a52503c73982908),(1,p 0x14948739c2108)] [])
theorem t172441_ok : checkTreeNode 11 72 12 [4,1,9,0,6,2,0,7,0,3] [11] [] t172441 = true := by
  decide +kernel
def t172440 : CertTree := (.branch false t199672 [(2,t199673),(3,t199674)])
theorem t172440_ok : checkTreeNode 11 72 12 [4,1,0,0,6,2,7,11,10,3] [] [] t172440 = true := by
  dsimp only [t172440, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t199672_ok,t199673_ok,t199674_ok]
  decide +kernel
def t172439 : CertTree := (.branch false t199669 [(2,t199670),(7,t199671)])
theorem t172439_ok : checkTreeNode 11 72 12 [4,1,0,11,6,2,7,0,10,3] [] [] t172439 = true := by
  dsimp only [t172439, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t199669_ok,t199670_ok,t199671_ok]
  decide +kernel
def t172438 : CertTree := (.dual 2 [(1,p 0x84202908)] [])
theorem t172438_ok : checkTreeNode 11 72 12 [4,1,11,0,6,2,7,0,10,3] [] [] t172438 = true := by
  decide +kernel
def t172437 : CertTree := (.dual 30 [(1,p 0x2a520e290610828f34518828c2),(2,p 0x15290710830d2c418820c2),(2,p 0x14840b1c318818c2),(1,p 0x2108)] [])
theorem t172437_ok : checkTreeNode 11 72 12 [4,1,0,0,6,2,7,0,10,3] [11] [] t172437 = true := by
  decide +kernel
def t172436 : CertTree := (.branch false t199666 [(2,t199667),(3,t199668)])
theorem t172436_ok : checkTreeNode 11 72 12 [4,1,0,0,6,2,7,10,11,3] [] [] t172436 = true := by
  dsimp only [t172436, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t199666_ok,t199667_ok,t199668_ok]
  decide +kernel
def t172435 : CertTree := (.conflictDup 3 5 6 8)
theorem t172435_ok : checkTreeNode 11 72 12 [4,1,0,11,6,2,7,10,0,3] [] [] t172435 = true := by
  decide +kernel
def t172434 : CertTree := (.dual 4 [(1,p 0xa4a43108),(1,p 0xa4a42108)] [])
theorem t172434_ok : checkTreeNode 11 72 12 [4,1,11,0,6,2,7,10,0,3] [] [] t172434 = true := by
  decide +kernel
def t172433 : CertTree := (.dual 30 [(1,p 0x2a5250292714930f34518828c2),(2,p 0x15292814938d2c418820c2),(2,p 0xa94940b1c318818c2),(1,p 0xa4a42108)] [])
theorem t172433_ok : checkTreeNode 11 72 12 [4,1,0,0,6,2,7,10,0,3] [11] [] t172433 = true := by
  decide +kernel
def t172432 : CertTree := (.conflictDup 4 7 7 9)
theorem t172432_ok : checkTreeNode 11 72 12 [4,1,0,7,6,2,11,10,9,3] [] [] t172432 = true := by
  decide +kernel
def t172431 : CertTree := (.conflictDup 1 3 8 10)
theorem t172431_ok : checkTreeNode 11 72 12 [4,1,11,7,6,2,0,10,9,3] [] [] t172431 = true := by
  decide +kernel
def t172430 : CertTree := (.dual 30 [(1,p 0xa94730839439c834518828c2),(2,p 0x54839839ca2c418820c2),(2,p 0x1e39cc1c318818c2),(1,p 0x39ce)] [])
theorem t172430_ok : checkTreeNode 11 72 12 [4,1,0,7,6,2,0,10,9,3] [11] [] t172430 = true := by
  decide +kernel
def t172429 : CertTree := (.advance 5 7 t199665)
theorem t172429_ok : checkTreeNode 11 72 12 [4,1,0,7,6,2,10,9,11,3] [] [] t172429 = true := by
  dsimp only [t172429, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t199665_ok]
  decide +kernel
def t172428 : CertTree := (.conflictDup 1 4 6 8)
theorem t172428_ok : checkTreeNode 11 72 12 [4,1,11,7,6,2,10,9,0,3] [] [] t172428 = true := by
  decide +kernel
def t172427 : CertTree := (.dual 30 [(1,p 0xa94940a49c524c34518828c2),(2,p 0x54a4a0524e2c418820c2),(2,p 0x2a52501c318818c2),(1,p 0x5252)] [])
theorem t172427_ok : checkTreeNode 11 72 12 [4,1,0,7,6,2,10,9,0,3] [11] [] t172427 = true := by
  decide +kernel
def t172426 : CertTree := (.branch false t199662 [(2,t199663),(4,t199664)])
theorem t172426_ok : checkTreeNode 11 72 12 [4,1,0,6,0,2,9,8,7,3] [] [] t172426 = true := by
  dsimp only [t172426, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t199662_ok,t199663_ok,t199664_ok]
  decide +kernel
def t172425 : CertTree := (.conflictDup 3 6 7 10)
theorem t172425_ok : checkTreeNode 11 72 12 [4,1,0,6,11,2,8,7,9,3] [] [] t172425 = true := by
  decide +kernel
def t172424 : CertTree := (.conflictDup 1 3 8 10)
theorem t172424_ok : checkTreeNode 11 72 12 [4,1,11,6,0,2,8,7,9,3] [] [] t172424 = true := by
  decide +kernel
def t172423 : CertTree := (.dual 30 [(1,p 0x22394834518828c2),(2,p 0x1e31482c418820c2),(2,p 0x1a29481c318818c2),(1,p 0x294a)] [])
theorem t172423_ok : checkTreeNode 11 72 12 [4,1,0,6,0,2,8,7,9,3] [11] [] t172423 = true := by
  decide +kernel
def t172422 : CertTree := (.branch false t199659 [(2,t199660),(4,t199661)])
theorem t172422_ok : checkTreeNode 11 72 12 [4,1,0,6,0,2,7,10,8,3] [] [] t172422 = true := by
  dsimp only [t172422, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t199659_ok,t199660_ok,t199661_ok]
  decide +kernel
def t172421 : CertTree := (.advance 4 6 t199658)
theorem t172421_ok : checkTreeNode 11 72 12 [4,1,0,6,10,2,7,0,8,3] [] [] t172421 = true := by
  dsimp only [t172421, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t199658_ok]
  decide +kernel
def t172420 : CertTree := (.conflictDup 4 6 8 10)
theorem t172420_ok : checkTreeNode 11 72 12 [4,1,0,6,11,2,7,8,10,3] [] [] t172420 = true := by
  decide +kernel
def t172419 : CertTree := (.conflictDup 1 4 7 9)
theorem t172419_ok : checkTreeNode 11 72 12 [4,1,11,6,0,2,7,8,10,3] [] [] t172419 = true := by
  decide +kernel
def t172418 : CertTree := (.dual 30 [(1,p 0x22394834518828c2),(2,p 0x1e31482c418820c2),(2,p 0x1a29481c318818c2),(1,p 0x294a)] [])
theorem t172418_ok : checkTreeNode 11 72 12 [4,1,0,6,0,2,7,8,10,3] [11] [] t172418 = true := by
  decide +kernel
def t172417 : CertTree := (.conflictDup 4 7 7 9)
theorem t172417_ok : checkTreeNode 11 72 12 [4,1,0,6,10,2,7,8,11,3] [] [] t172417 = true := by
  decide +kernel
def t172416 : CertTree := (.conflictDup 2 4 5 8)
theorem t172416_ok : checkTreeNode 11 72 12 [4,1,11,6,10,2,7,8,0,3] [] [] t172416 = true := by
  decide +kernel
def t172415 : CertTree := (.dual 30 [(1,p 0xa94940a49c524c34518828c2),(2,p 0x54a4a0524e2c418820c2),(2,p 0x2a52501c318818c2),(1,p 0x5252)] [])
theorem t172415_ok : checkTreeNode 11 72 12 [4,1,0,6,10,2,7,8,0,3] [11] [] t172415 = true := by
  decide +kernel
def t172414 : CertTree := (.branch false t199655 [(2,t199656),(6,t199657)])
theorem t172414_ok : checkTreeNode 11 72 12 [4,1,0,6,7,2,0,10,8,3] [] [] t172414 = true := by
  dsimp only [t172414, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t199655_ok,t199656_ok,t199657_ok]
  decide +kernel
def t172413 : CertTree := (.advance 5 7 t199654)
theorem t172413_ok : checkTreeNode 11 72 12 [4,1,0,6,7,2,10,0,8,3] [] [] t172413 = true := by
  dsimp only [t172413, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t199654_ok]
  decide +kernel
def t172412 : CertTree := (.conflictDup 4 7 7 9)
theorem t172412_ok : checkTreeNode 11 72 12 [4,1,0,6,7,2,10,8,11,3] [] [] t172412 = true := by
  decide +kernel
def t172411 : CertTree := (.conflictDup 1 4 6 8)
theorem t172411_ok : checkTreeNode 11 72 12 [4,1,11,6,7,2,10,8,0,3] [] [] t172411 = true := by
  decide +kernel
def t172410 : CertTree := (.dual 30 [(1,p 0xa94940a49c524c34518828c2),(2,p 0x54a4a0524e2c418820c2),(2,p 0x2a52501c318818c2),(1,p 0x5252)] [])
theorem t172410_ok : checkTreeNode 11 72 12 [4,1,0,6,7,2,10,8,0,3] [11] [] t172410 = true := by
  decide +kernel
def t137352 : CertTree := (.branch false t172451 [(2,t172452),(3,t172453),(6,t172454)])
theorem t137352_ok : checkTreeNode 11 72 11 [4,1,0,0,6,2,0,9,7,3] [] [] t137352 = true := by
  dsimp only [t137352, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t172451_ok,t172452_ok,t172453_ok,t172454_ok]
  decide +kernel
def t137351 : CertTree := (.advance 5 7 t172450)
theorem t137351_ok : checkTreeNode 11 72 11 [4,1,0,0,6,2,9,0,7,3] [] [] t137351 = true := by
  dsimp only [t137351, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t172450_ok]
  decide +kernel
def t137350 : CertTree := (.branch false t172446 [(2,t172447),(6,t172448),(7,t172449)])
theorem t137350_ok : checkTreeNode 11 72 11 [4,1,0,9,6,2,0,0,7,3] [] [] t137350 = true := by
  dsimp only [t137350, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t172446_ok,t172447_ok,t172448_ok,t172449_ok]
  decide +kernel
def t137349 : CertTree := (.conflictDup 5 7 8 10)
theorem t137349_ok : checkTreeNode 11 72 11 [4,1,0,0,6,2,10,7,9,3] [] [] t137349 = true := by
  decide +kernel
def t137348 : CertTree := (.conflictDup 3 5 7 9)
theorem t137348_ok : checkTreeNode 11 72 11 [4,1,0,10,6,2,0,7,9,3] [] [] t137348 = true := by
  decide +kernel
def t137347 : CertTree := (.advance 1 3 t172445)
theorem t137347_ok : checkTreeNode 11 72 11 [4,1,10,0,6,2,0,7,9,3] [] [] t137347 = true := by
  dsimp only [t137347, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t172445_ok]
  decide +kernel
def t137346 : CertTree := (.dual 30 [(1,p 0x1528e610728f34518828c2),(2,p 0x1520e60e728d2c418820c2),(2,p 0x78e730b1c318818c2),(1,p 0x739c2108)] [])
theorem t137346_ok : checkTreeNode 11 72 11 [4,1,0,0,6,2,0,7,9,3] [10] [] t137346 = true := by
  decide +kernel
def t137345 : CertTree := (.conflictDup 4 7 7 9)
theorem t137345_ok : checkTreeNode 11 72 11 [4,1,0,0,6,2,9,7,10,3] [] [] t137345 = true := by
  decide +kernel
def t137344 : CertTree := (.conflictDup 3 5 6 8)
theorem t137344_ok : checkTreeNode 11 72 11 [4,1,0,10,6,2,9,7,0,3] [] [] t137344 = true := by
  decide +kernel
def t137343 : CertTree := (.conflictDup 1 3 5 7)
theorem t137343_ok : checkTreeNode 11 72 11 [4,1,10,0,6,2,9,7,0,3] [] [] t137343 = true := by
  decide +kernel
def t137342 : CertTree := (.dual 30 [(1,p 0x2a5250292714930f34518828c2),(2,p 0x15292814938d2c418820c2),(2,p 0xa94940b1c318818c2),(1,p 0xa4a42108)] [])
theorem t137342_ok : checkTreeNode 11 72 11 [4,1,0,0,6,2,9,7,0,3] [10] [] t137342 = true := by
  decide +kernel
def t137341 : CertTree := (.conflictDup 3 6 7 9)
theorem t137341_ok : checkTreeNode 11 72 11 [4,1,0,9,6,2,0,7,10,3] [] [] t137341 = true := by
  decide +kernel
def t137340 : CertTree := (.conflictDup 3 6 6 8)
theorem t137340_ok : checkTreeNode 11 72 11 [4,1,0,9,6,2,10,7,0,3] [] [] t137340 = true := by
  decide +kernel
def t137339 : CertTree := (.conflictDup 0 3 3 5)
theorem t137339_ok : checkTreeNode 11 72 11 [4,1,10,9,6,2,0,7,0,3] [] [] t137339 = true := by
  decide +kernel
def t137338 : CertTree := (.dual 30 [(1,p 0x54a4a0a94730839439c834518828c2),(2,p 0x2a525054839839ca2c418820c2),(2,p 0x1529281e39cc1c318818c2),(1,p 0xa4a439ce)] [])
theorem t137338_ok : checkTreeNode 11 72 11 [4,1,0,9,6,2,0,7,0,3] [10] [] t137338 = true := by
  decide +kernel
def t137337 : CertTree := (.branch false t172441 [(3,t172442),(6,t172443),(8,t172444)])
theorem t137337_ok : checkTreeNode 11 72 11 [4,1,9,0,6,2,0,7,0,3] [] [] t137337 = true := by
  dsimp only [t137337, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t172441_ok,t172442_ok,t172443_ok,t172444_ok]
  decide +kernel
def t137336 : CertTree := (.branch false t172437 [(2,t172438),(3,t172439),(7,t172440)])
theorem t137336_ok : checkTreeNode 11 72 11 [4,1,0,0,6,2,7,0,10,3] [] [] t137336 = true := by
  dsimp only [t137336, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t172437_ok,t172438_ok,t172439_ok,t172440_ok]
  decide +kernel
def t137335 : CertTree := (.branch false t172433 [(2,t172434),(3,t172435),(8,t172436)])
theorem t137335_ok : checkTreeNode 11 72 11 [4,1,0,0,6,2,7,10,0,3] [] [] t137335 = true := by
  dsimp only [t137335, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t172433_ok,t172434_ok,t172435_ok,t172436_ok]
  decide +kernel
def t137334 : CertTree := (.dual 9997 [(714,p 0x555290714830a41442083c718830c2),(715,p 0x264210)] [])
theorem t137334_ok : checkTreeNode 11 72 11 [4,1,0,10,6,2,7,0,0,3] [] [] t137334 = true := by
  decide +kernel
def t137333 : CertTree := (.conflictDup 0 3 4 7)
theorem t137333_ok : checkTreeNode 11 72 11 [4,1,10,0,6,2,7,0,0,3] [] [] t137333 = true := by
  decide +kernel
def t137332 : CertTree := (.dual 30 [(1,p 0xaaa520e290610828f34518828c2),(2,p 0x555290710830d2c418820c2),(2,p 0xa94840b1c318818c2),(1,p 0xa4a42108)] [])
theorem t137332_ok : checkTreeNode 11 72 11 [4,1,0,0,6,2,7,0,0,3] [10] [] t137332 = true := by
  decide +kernel
def t137331 : CertTree := (.branch false t172430 [(2,t172431),(6,t172432)])
theorem t137331_ok : checkTreeNode 11 72 11 [4,1,0,7,6,2,0,10,9,3] [] [] t137331 = true := by
  dsimp only [t137331, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t172430_ok,t172431_ok,t172432_ok]
  decide +kernel
def t137330 : CertTree := (.conflictDup 5 7 8 10)
theorem t137330_ok : checkTreeNode 11 72 11 [4,1,0,7,6,2,10,0,9,3] [] [] t137330 = true := by
  decide +kernel
def t137329 : CertTree := (.conflictDup 0 3 3 6)
theorem t137329_ok : checkTreeNode 11 72 11 [4,1,10,7,6,2,0,0,9,3] [] [] t137329 = true := by
  decide +kernel
def t137328 : CertTree := (.dual 30 [(1,p 0x2aa94730839439c834518828c2),(2,p 0x1554839839ca2c418820c2),(2,p 0xa9e39cc1c318818c2),(1,p 0x39ce)] [])
theorem t137328_ok : checkTreeNode 11 72 11 [4,1,0,7,6,2,0,0,9,3] [10] [] t137328 = true := by
  decide +kernel
def t137327 : CertTree := (.conflictDup 3 5 8 10)
theorem t137327_ok : checkTreeNode 11 72 11 [4,1,0,7,6,2,0,9,10,3] [] [] t137327 = true := by
  decide +kernel
def t137326 : CertTree := (.branch false t172427 [(2,t172428),(8,t172429)])
theorem t137326_ok : checkTreeNode 11 72 11 [4,1,0,7,6,2,10,9,0,3] [] [] t137326 = true := by
  dsimp only [t137326, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t172427_ok,t172428_ok,t172429_ok]
  decide +kernel
def t137325 : CertTree := (.conflictDup 0 3 3 6)
theorem t137325_ok : checkTreeNode 11 72 11 [4,1,10,7,6,2,0,9,0,3] [] [] t137325 = true := by
  decide +kernel
def t137324 : CertTree := (.dual 30 [(1,p 0x54a4a0a94730839439c834518828c2),(2,p 0x2a525054839839ca2c418820c2),(2,p 0x1529281e39cc1c318818c2),(1,p 0xa4a439ce)] [])
theorem t137324_ok : checkTreeNode 11 72 11 [4,1,0,7,6,2,0,9,0,3] [10] [] t137324 = true := by
  decide +kernel
def t137323 : CertTree := (.advance 5 7 t172426)
theorem t137323_ok : checkTreeNode 11 72 11 [4,1,0,6,0,2,9,8,7,3] [] [] t137323 = true := by
  dsimp only [t137323, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t172426_ok]
  decide +kernel
def t137322 : CertTree := (.branch false t172423 [(2,t172424),(4,t172425)])
theorem t137322_ok : checkTreeNode 11 72 11 [4,1,0,6,0,2,8,7,9,3] [] [] t137322 = true := by
  dsimp only [t137322, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t172423_ok,t172424_ok,t172425_ok]
  decide +kernel
def t137321 : CertTree := (.advance 8 10 t172422)
theorem t137321_ok : checkTreeNode 11 72 11 [4,1,0,6,0,2,7,10,8,3] [] [] t137321 = true := by
  dsimp only [t137321, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t172422_ok]
  decide +kernel
def t137320 : CertTree := (.advance 8 10 t172421)
theorem t137320_ok : checkTreeNode 11 72 11 [4,1,0,6,10,2,7,0,8,3] [] [] t137320 = true := by
  dsimp only [t137320, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t172421_ok]
  decide +kernel
def t137319 : CertTree := (.conflictDup 1 3 8 10)
theorem t137319_ok : checkTreeNode 11 72 11 [4,1,10,6,0,2,7,0,8,3] [] [] t137319 = true := by
  decide +kernel
def t137318 : CertTree := (.dual 7 [(1,p 0x2a520e21061e31482c418820c2)] [])
theorem t137318_ok : checkTreeNode 11 72 11 [4,1,0,6,0,2,7,0,8,3] [10] [] t137318 = true := by
  decide +kernel
def t137317 : CertTree := (.branch false t172418 [(2,t172419),(4,t172420)])
theorem t137317_ok : checkTreeNode 11 72 11 [4,1,0,6,0,2,7,8,10,3] [] [] t137317 = true := by
  dsimp only [t137317, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t172418_ok,t172419_ok,t172420_ok]
  decide +kernel
def t137316 : CertTree := (.branch false t172415 [(2,t172416),(8,t172417)])
theorem t137316_ok : checkTreeNode 11 72 11 [4,1,0,6,10,2,7,8,0,3] [] [] t137316 = true := by
  dsimp only [t137316, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t172415_ok,t172416_ok,t172417_ok]
  decide +kernel
def t137315 : CertTree := (.conflictDup 0 3 6 8)
theorem t137315_ok : checkTreeNode 11 72 11 [4,1,10,6,0,2,7,8,0,3] [] [] t137315 = true := by
  decide +kernel
def t137314 : CertTree := (.dual 30 [(1,p 0x54a4a0524e292622394834518828c2),(2,p 0x2a525029271e31482c418820c2),(2,p 0x1529281a29481c318818c2),(1,p 0xa4a4294a)] [])
theorem t137314_ok : checkTreeNode 11 72 11 [4,1,0,6,0,2,7,8,0,3] [10] [] t137314 = true := by
  decide +kernel
def t137313 : CertTree := (.advance 8 10 t172414)
theorem t137313_ok : checkTreeNode 11 72 11 [4,1,0,6,7,2,0,10,8,3] [] [] t137313 = true := by
  dsimp only [t137313, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t172414_ok]
  decide +kernel
def t137312 : CertTree := (.advance 8 10 t172413)
theorem t137312_ok : checkTreeNode 11 72 11 [4,1,0,6,7,2,10,0,8,3] [] [] t137312 = true := by
  dsimp only [t137312, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t172413_ok]
  decide +kernel
def t137311 : CertTree := (.conflictDup 1 3 8 10)
theorem t137311_ok : checkTreeNode 11 72 11 [4,1,10,6,7,2,0,0,8,3] [] [] t137311 = true := by
  decide +kernel
def t137310 : CertTree := (.dual 30 [(1,p 0x2aa94730839439c834518828c2),(2,p 0x1554839839ca2c418820c2),(2,p 0xa9e39cc1c318818c2),(1,p 0x39ce)] [])
theorem t137310_ok : checkTreeNode 11 72 11 [4,1,0,6,7,2,0,0,8,3] [10] [] t137310 = true := by
  decide +kernel
def t137309 : CertTree := (.conflictDup 3 5 8 10)
theorem t137309_ok : checkTreeNode 11 72 11 [4,1,0,6,7,2,0,8,10,3] [] [] t137309 = true := by
  decide +kernel
def t137308 : CertTree := (.branch false t172410 [(2,t172411),(8,t172412)])
theorem t137308_ok : checkTreeNode 11 72 11 [4,1,0,6,7,2,10,8,0,3] [] [] t137308 = true := by
  dsimp only [t137308, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t172410_ok,t172411_ok,t172412_ok]
  decide +kernel
def t137307 : CertTree := (.conflictDup 0 3 3 6)
theorem t137307_ok : checkTreeNode 11 72 11 [4,1,10,6,7,2,0,8,0,3] [] [] t137307 = true := by
  decide +kernel
def t137306 : CertTree := (.dual 30 [(1,p 0x54a4a0a94730839439c834518828c2),(2,p 0x2a525054839839ca2c418820c2),(2,p 0x1529281e39cc1c318818c2),(1,p 0xa4a439ce)] [])
theorem t137306_ok : checkTreeNode 11 72 11 [4,1,0,6,7,2,0,8,0,3] [10] [] t137306 = true := by
  decide +kernel
def t98499 : CertTree := (.advance 8 10 t137352)
theorem t98499_ok : checkTreeNode 11 72 10 [4,1,0,0,6,2,0,9,7,3] [] [] t98499 = true := by
  dsimp only [t98499, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t137352_ok]
  decide +kernel
def t98498 : CertTree := (.advance 8 10 t137351)
theorem t98498_ok : checkTreeNode 11 72 10 [4,1,0,0,6,2,9,0,7,3] [] [] t98498 = true := by
  dsimp only [t98498, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t137351_ok]
  decide +kernel
def t98497 : CertTree := (.advance 8 10 t137350)
theorem t98497_ok : checkTreeNode 11 72 10 [4,1,0,9,6,2,0,0,7,3] [] [] t98497 = true := by
  dsimp only [t98497, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t137350_ok]
  decide +kernel
def t98496 : CertTree := (.conflictDup 1 3 8 10)
theorem t98496_ok : checkTreeNode 11 72 10 [4,1,9,0,6,2,0,0,7,3] [] [] t98496 = true := by
  decide +kernel
def t98495 : CertTree := (.dual 30 [(1,p 0x55528e610728f34518828c2),(2,p 0x55520e60e728d2c418820c2),(2,p 0x2a78e730b1c318818c2),(1,p 0x739c2108)] [])
theorem t98495_ok : checkTreeNode 11 72 10 [4,1,0,0,6,2,0,0,7,3] [9] [] t98495 = true := by
  decide +kernel
def t98494 : CertTree := (.branch false t137346 [(2,t137347),(3,t137348),(6,t137349)])
theorem t98494_ok : checkTreeNode 11 72 10 [4,1,0,0,6,2,0,7,9,3] [] [] t98494 = true := by
  dsimp only [t98494, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t137346_ok,t137347_ok,t137348_ok,t137349_ok]
  decide +kernel
def t98493 : CertTree := (.branch false t137342 [(2,t137343),(3,t137344),(8,t137345)])
theorem t98493_ok : checkTreeNode 11 72 10 [4,1,0,0,6,2,9,7,0,3] [] [] t98493 = true := by
  dsimp only [t98493, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t137342_ok,t137343_ok,t137344_ok,t137345_ok]
  decide +kernel
def t98492 : CertTree := (.branch false t137338 [(2,t137339),(6,t137340),(8,t137341)])
theorem t98492_ok : checkTreeNode 11 72 10 [4,1,0,9,6,2,0,7,0,3] [] [] t98492 = true := by
  dsimp only [t98492, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t137338_ok,t137339_ok,t137340_ok,t137341_ok]
  decide +kernel
def t98491 : CertTree := (.advance 1 3 t137337)
theorem t98491_ok : checkTreeNode 11 72 10 [4,1,9,0,6,2,0,7,0,3] [] [] t98491 = true := by
  dsimp only [t98491, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t137337_ok]
  decide +kernel
def t98490 : CertTree := (.dual 30 [(1,p 0xa94941528e610728f34518828c2),(2,p 0xa94941520e60e728d2c418820c2),(2,p 0x54a4a078e730b1c318818c2),(1,p 0x14948739c2108)] [])
theorem t98490_ok : checkTreeNode 11 72 10 [4,1,0,0,6,2,0,7,0,3] [9] [] t98490 = true := by
  decide +kernel
def t98489 : CertTree := (.branch false t137332 [(2,t137333),(3,t137334),(7,t137335),(8,t137336)])
theorem t98489_ok : checkTreeNode 11 72 10 [4,1,0,0,6,2,7,0,0,3] [] [] t98489 = true := by
  dsimp only [t98489, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t137332_ok,t137333_ok,t137334_ok,t137335_ok,t137336_ok]
  decide +kernel
def t98488 : CertTree := (.branch false t137328 [(2,t137329),(6,t137330),(7,t137331)])
theorem t98488_ok : checkTreeNode 11 72 10 [4,1,0,7,6,2,0,0,9,3] [] [] t98488 = true := by
  dsimp only [t98488, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t137328_ok,t137329_ok,t137330_ok,t137331_ok]
  decide +kernel
def t98487 : CertTree := (.branch false t137324 [(2,t137325),(6,t137326),(8,t137327)])
theorem t98487_ok : checkTreeNode 11 72 10 [4,1,0,7,6,2,0,9,0,3] [] [] t98487 = true := by
  dsimp only [t98487, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t137324_ok,t137325_ok,t137326_ok,t137327_ok]
  decide +kernel
def t98486 : CertTree := (.dual 16 [(1,p 0x555290714830a41442083c718830c2),(1,p 0x1521080e18c4),(2,p 0x2a4210)] [])
theorem t98486_ok : checkTreeNode 11 72 10 [4,1,0,7,6,2,9,0,0,3] [] [] t98486 = true := by
  decide +kernel
def t98485 : CertTree := (.dual 30 [(1,p 0xaaaa94730839439c8),(2,p 0x55554839839ca),(2,p 0x2aa9e39cc),(1,p 0xa4a439ce)] [])
theorem t98485_ok : checkTreeNode 11 72 10 [4,1,9,7,6,2,0,0,0,3] [] [] t98485 = true := by
  decide +kernel
def t98484 : CertTree := (.dual 30 [(1,p 0xaaaa94730839439c834518828c2),(2,p 0x55554839839ca2c418820c2),(2,p 0x2aa9e39cc1c318818c2),(1,p 0xa4a439ce)] [])
theorem t98484_ok : checkTreeNode 11 72 10 [4,1,0,7,6,2,0,0,0,3] [9] [] t98484 = true := by
  decide +kernel
def t98483 : CertTree := (.advance 8 10 t137323)
theorem t98483_ok : checkTreeNode 11 72 10 [4,1,0,6,0,2,9,8,7,3] [] [] t98483 = true := by
  dsimp only [t98483, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t137323_ok]
  decide +kernel
def t98482 : CertTree := (.conflictDup 3 5 7 9)
theorem t98482_ok : checkTreeNode 11 72 10 [4,1,0,6,9,2,0,8,7,3] [] [] t98482 = true := by
  decide +kernel
def t98481 : CertTree := (.conflictDup 1 3 8 10)
theorem t98481_ok : checkTreeNode 11 72 10 [4,1,9,6,0,2,0,8,7,3] [] [] t98481 = true := by
  decide +kernel
def t98480 : CertTree := (.dual 30 [(1,p 0x1528e622394834518828c2),(2,p 0x1520e61e31482c418820c2),(2,p 0xf1ce61a29481c318818c2),(1,p 0x739c294a)] [])
theorem t98480_ok : checkTreeNode 11 72 10 [4,1,0,6,0,2,0,8,7,3] [9] [] t98480 = true := by
  decide +kernel
def t98479 : CertTree := (.conflictDup 5 7 8 10)
theorem t98479_ok : checkTreeNode 11 72 10 [4,1,0,6,0,2,9,7,8,3] [] [] t98479 = true := by
  decide +kernel
def t98478 : CertTree := (.conflictDup 4 6 8 10)
theorem t98478_ok : checkTreeNode 11 72 10 [4,1,0,6,9,2,0,7,8,3] [] [] t98478 = true := by
  decide +kernel
def t98477 : CertTree := (.conflictDup 2 4 7 9)
theorem t98477_ok : checkTreeNode 11 72 10 [4,1,9,6,0,2,0,7,8,3] [] [] t98477 = true := by
  decide +kernel
def t98476 : CertTree := (.dual 30 [(1,p 0x1528e622394834518828c2),(2,p 0x1520e61e31482c418820c2),(2,p 0xf1ce61a29481c318818c2),(1,p 0x739c294a)] [])
theorem t98476_ok : checkTreeNode 11 72 10 [4,1,0,6,0,2,0,7,8,3] [9] [] t98476 = true := by
  decide +kernel
def t98475 : CertTree := (.advance 5 7 t137322)
theorem t98475_ok : checkTreeNode 11 72 10 [4,1,0,6,0,2,8,7,9,3] [] [] t98475 = true := by
  dsimp only [t98475, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t137322_ok]
  decide +kernel
def t98474 : CertTree := (.conflictDup 3 5 6 8)
theorem t98474_ok : checkTreeNode 11 72 10 [4,1,0,6,9,2,8,7,0,3] [] [] t98474 = true := by
  decide +kernel
def t98473 : CertTree := (.conflictDup 2 4 6 8)
theorem t98473_ok : checkTreeNode 11 72 10 [4,1,9,6,0,2,8,7,0,3] [] [] t98473 = true := by
  decide +kernel
def t98472 : CertTree := (.dual 30 [(1,p 0x54a4a0524e292622394834518828c2),(2,p 0x2a525029271e31482c418820c2),(2,p 0x1529281a29481c318818c2),(1,p 0xa4a4294a)] [])
theorem t98472_ok : checkTreeNode 11 72 10 [4,1,0,6,0,2,8,7,0,3] [9] [] t98472 = true := by
  decide +kernel
def t98471 : CertTree := (.conflictDup 3 6 7 9)
theorem t98471_ok : checkTreeNode 11 72 10 [4,1,0,6,8,2,0,7,9,3] [] [] t98471 = true := by
  decide +kernel
def t98470 : CertTree := (.conflictDup 3 6 6 8)
theorem t98470_ok : checkTreeNode 11 72 10 [4,1,0,6,8,2,9,7,0,3] [] [] t98470 = true := by
  decide +kernel
def t98469 : CertTree := (.conflictDup 1 3 4 6)
theorem t98469_ok : checkTreeNode 11 72 10 [4,1,9,6,8,2,0,7,0,3] [] [] t98469 = true := by
  decide +kernel
def t98468 : CertTree := (.dual 30 [(1,p 0x54a4a0a94730839439c834518828c2),(2,p 0x2a525054839839ca2c418820c2),(2,p 0x1529281e39cc1c318818c2),(1,p 0xa4a439ce)] [])
theorem t98468_ok : checkTreeNode 11 72 10 [4,1,0,6,8,2,0,7,0,3] [9] [] t98468 = true := by
  decide +kernel
def t98467 : CertTree := (.branch false t137318 [(2,t137319),(4,t137320),(7,t137321)])
theorem t98467_ok : checkTreeNode 11 72 10 [4,1,0,6,0,2,7,0,8,3] [] [] t98467 = true := by
  dsimp only [t98467, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t137318_ok,t137319_ok,t137320_ok,t137321_ok]
  decide +kernel
def t98466 : CertTree := (.branch false t137314 [(2,t137315),(4,t137316),(8,t137317)])
theorem t98466_ok : checkTreeNode 11 72 10 [4,1,0,6,0,2,7,8,0,3] [] [] t98466 = true := by
  dsimp only [t98466, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t137314_ok,t137315_ok,t137316_ok,t137317_ok]
  decide +kernel
def t98465 : CertTree := (.branch false t137310 [(2,t137311),(6,t137312),(7,t137313)])
theorem t98465_ok : checkTreeNode 11 72 10 [4,1,0,6,7,2,0,0,8,3] [] [] t98465 = true := by
  dsimp only [t98465, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t137310_ok,t137311_ok,t137312_ok,t137313_ok]
  decide +kernel
def t98464 : CertTree := (.branch false t137306 [(2,t137307),(6,t137308),(8,t137309)])
theorem t98464_ok : checkTreeNode 11 72 10 [4,1,0,6,7,2,0,8,0,3] [] [] t98464 = true := by
  dsimp only [t98464, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t137306_ok,t137307_ok,t137308_ok,t137309_ok]
  decide +kernel
def t60537 : CertTree := (.branch false t98495 [(2,t98496),(3,t98497),(6,t98498),(7,t98499)])
theorem t60537_ok : checkTreeNode 11 72 9 [4,1,0,0,6,2,0,0,7,3] [] [] t60537 = true := by
  dsimp only [t60537, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t98495_ok,t98496_ok,t98497_ok,t98498_ok,t98499_ok]
  decide +kernel
def t60536 : CertTree := (.branch false t98490 [(2,t98491),(3,t98492),(6,t98493),(8,t98494)])
theorem t60536_ok : checkTreeNode 11 72 9 [4,1,0,0,6,2,0,7,0,3] [] [] t60536 = true := by
  dsimp only [t60536, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t98490_ok,t98491_ok,t98492_ok,t98493_ok,t98494_ok]
  decide +kernel
def t60535 : CertTree := (.advance 5 7 t98489)
theorem t60535_ok : checkTreeNode 11 72 9 [4,1,0,0,6,2,7,0,0,3] [] [] t60535 = true := by
  dsimp only [t60535, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t98489_ok]
  decide +kernel
def t60534 : CertTree := (.branch false t98484 [(2,t98485),(6,t98486),(7,t98487),(8,t98488)])
theorem t60534_ok : checkTreeNode 11 72 9 [4,1,0,7,6,2,0,0,0,3] [] [] t60534 = true := by
  dsimp only [t60534, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t98484_ok,t98485_ok,t98486_ok,t98487_ok,t98488_ok]
  decide +kernel
def t60533 : CertTree := (.branch false t98480 [(2,t98481),(4,t98482),(6,t98483)])
theorem t60533_ok : checkTreeNode 11 72 9 [4,1,0,6,0,2,0,8,7,3] [] [] t60533 = true := by
  dsimp only [t60533, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t98480_ok,t98481_ok,t98482_ok,t98483_ok]
  decide +kernel
def t60532 : CertTree := (.conflictDup 5 7 8 10)
theorem t60532_ok : checkTreeNode 11 72 9 [4,1,0,6,0,2,8,0,7,3] [] [] t60532 = true := by
  decide +kernel
def t60531 : CertTree := (.conflictDup 4 6 8 10)
theorem t60531_ok : checkTreeNode 11 72 9 [4,1,0,6,8,2,0,0,7,3] [] [] t60531 = true := by
  decide +kernel
def t60530 : CertTree := (.dual 2 [(1,p 0x133c7398314a)] [])
theorem t60530_ok : checkTreeNode 11 72 9 [4,1,8,6,0,2,0,0,7,3] [] [] t60530 = true := by
  decide +kernel
def t60529 : CertTree := (.dual 30 [(1,p 0x55528e622394834518828c2),(2,p 0x55520e61e31482c418820c2),(2,p 0x54f1ce61a29481c318818c2),(1,p 0x739c294a)] [])
theorem t60529_ok : checkTreeNode 11 72 9 [4,1,0,6,0,2,0,0,7,3] [8] [] t60529 = true := by
  decide +kernel
def t60528 : CertTree := (.branch false t98476 [(2,t98477),(4,t98478),(6,t98479)])
theorem t60528_ok : checkTreeNode 11 72 9 [4,1,0,6,0,2,0,7,8,3] [] [] t60528 = true := by
  dsimp only [t60528, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t98476_ok,t98477_ok,t98478_ok,t98479_ok]
  decide +kernel
def t60527 : CertTree := (.branch false t98472 [(2,t98473),(4,t98474),(8,t98475)])
theorem t60527_ok : checkTreeNode 11 72 9 [4,1,0,6,0,2,8,7,0,3] [] [] t60527 = true := by
  dsimp only [t60527, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t98472_ok,t98473_ok,t98474_ok,t98475_ok]
  decide +kernel
def t60526 : CertTree := (.branch false t98468 [(2,t98469),(6,t98470),(8,t98471)])
theorem t60526_ok : checkTreeNode 11 72 9 [4,1,0,6,8,2,0,7,0,3] [] [] t60526 = true := by
  dsimp only [t60526, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t98468_ok,t98469_ok,t98470_ok,t98471_ok]
  decide +kernel
def t60525 : CertTree := (.dual 4 [(1,p 0xa94941120e61a3148)] [])
theorem t60525_ok : checkTreeNode 11 72 9 [4,1,8,6,0,2,0,7,0,3] [] [] t60525 = true := by
  decide +kernel
def t60524 : CertTree := (.dual 30 [(1,p 0xa94941528e622394834518828c2),(2,p 0xa94941520e61e31482c418820c2),(2,p 0xa94940f1ce61a29481c318818c2),(1,p 0x14948739c294a)] [])
theorem t60524_ok : checkTreeNode 11 72 9 [4,1,0,6,0,2,0,7,0,3] [8] [] t60524 = true := by
  decide +kernel
def t60523 : CertTree := (.advance 5 7 t98467)
theorem t60523_ok : checkTreeNode 11 72 9 [4,1,0,6,0,2,7,0,8,3] [] [] t60523 = true := by
  dsimp only [t60523, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t98467_ok]
  decide +kernel
def t60522 : CertTree := (.advance 5 7 t98466)
theorem t60522_ok : checkTreeNode 11 72 9 [4,1,0,6,0,2,7,8,0,3] [] [] t60522 = true := by
  dsimp only [t60522, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t98466_ok]
  decide +kernel
def t60521 : CertTree := (.dual 9997 [(714,p 0x555290714830a41442083c718830c2),(715,p 0x264210),(2142,p 0x4a52)] [])
theorem t60521_ok : checkTreeNode 11 72 9 [4,1,0,6,8,2,7,0,0,3] [] [] t60521 = true := by
  decide +kernel
def t60520 : CertTree := (.conflictDup 1 3 5 7)
theorem t60520_ok : checkTreeNode 11 72 9 [4,1,8,6,0,2,7,0,0,3] [] [] t60520 = true := by
  decide +kernel
def t60519 : CertTree := (.dual 30 [(1,p 0xaaa520e290622394834518828c2),(2,p 0xaaa520e21061e31482c418820c2),(2,p 0x1529081a29481c318818c2),(1,p 0xa4a4294a)] [])
theorem t60519_ok : checkTreeNode 11 72 9 [4,1,0,6,0,2,7,0,0,3] [8] [] t60519 = true := by
  decide +kernel
def t60518 : CertTree := (.advance 4 6 t98465)
theorem t60518_ok : checkTreeNode 11 72 9 [4,1,0,6,7,2,0,0,8,3] [] [] t60518 = true := by
  dsimp only [t60518, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t98465_ok]
  decide +kernel
def t60517 : CertTree := (.advance 4 6 t98464)
theorem t60517_ok : checkTreeNode 11 72 9 [4,1,0,6,7,2,0,8,0,3] [] [] t60517 = true := by
  dsimp only [t60517, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t98464_ok]
  decide +kernel
def t60516 : CertTree := (.dual 9997 [(714,p 0x555290714830a41442083c718830c2),(715,p 0x264210),(2142,p 0x4a52)] [])
theorem t60516_ok : checkTreeNode 11 72 9 [4,1,0,6,7,2,8,0,0,3] [] [] t60516 = true := by
  decide +kernel
def t60515 : CertTree := (.conflictDup 1 3 4 6)
theorem t60515_ok : checkTreeNode 11 72 9 [4,1,8,6,7,2,0,0,0,3] [] [] t60515 = true := by
  decide +kernel
def t60514 : CertTree := (.dual 30 [(1,p 0xaaaa94730839439c834518828c2),(2,p 0x55554839839ca2c418820c2),(2,p 0x2aa9e39cc1c318818c2),(1,p 0xa4a439ce)] [])
theorem t60514_ok : checkTreeNode 11 72 9 [4,1,0,6,7,2,0,0,0,3] [8] [] t60514 = true := by
  decide +kernel
def t30867 : CertTree := (.advance 4 6 t60537)
theorem t30867_ok : checkTreeNode 11 72 8 [4,1,0,0,6,2,0,0,7,3] [] [] t30867 = true := by
  dsimp only [t30867, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t60537_ok]
  decide +kernel
def t30866 : CertTree := (.advance 4 6 t60536)
theorem t30866_ok : checkTreeNode 11 72 8 [4,1,0,0,6,2,0,7,0,3] [] [] t30866 = true := by
  dsimp only [t30866, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t60536_ok]
  decide +kernel
def t30865 : CertTree := (.advance 4 6 t60535)
theorem t30865_ok : checkTreeNode 11 72 8 [4,1,0,0,6,2,7,0,0,3] [] [] t30865 = true := by
  dsimp only [t30865, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t60535_ok]
  decide +kernel
def t30864 : CertTree := (.advance 4 6 t60534)
theorem t30864_ok : checkTreeNode 11 72 8 [4,1,0,7,6,2,0,0,0,3] [] [] t30864 = true := by
  dsimp only [t30864, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t60534_ok]
  decide +kernel
def t30863 : CertTree := (.conflictDup 1 3 4 6)
theorem t30863_ok : checkTreeNode 11 72 8 [4,1,7,0,6,2,0,0,0,3] [] [] t30863 = true := by
  decide +kernel
def t30862 : CertTree := (.dual 30 [(1,p 0x1555528e610728f34518828c2),(2,p 0x1555520e60e728d2c418820c2),(2,p 0xaaa78e730b1c318818c2),(1,p 0x14948739c2108)] [])
theorem t30862_ok : checkTreeNode 11 72 8 [4,1,0,0,6,2,0,0,0,3] [7] [] t30862 = true := by
  decide +kernel
def t30861 : CertTree := (.branch false t60529 [(2,t60530),(4,t60531),(6,t60532),(7,t60533)])
theorem t30861_ok : checkTreeNode 11 72 8 [4,1,0,6,0,2,0,0,7,3] [] [] t30861 = true := by
  dsimp only [t30861, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t60529_ok,t60530_ok,t60531_ok,t60532_ok,t60533_ok]
  decide +kernel
def t30860 : CertTree := (.branch false t60524 [(2,t60525),(4,t60526),(6,t60527),(8,t60528)])
theorem t30860_ok : checkTreeNode 11 72 8 [4,1,0,6,0,2,0,7,0,3] [] [] t30860 = true := by
  dsimp only [t30860, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t60524_ok,t60525_ok,t60526_ok,t60527_ok,t60528_ok]
  decide +kernel
def t30859 : CertTree := (.branch false t60519 [(2,t60520),(4,t60521),(7,t60522),(8,t60523)])
theorem t30859_ok : checkTreeNode 11 72 8 [4,1,0,6,0,2,7,0,0,3] [] [] t30859 = true := by
  dsimp only [t30859, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t60519_ok,t60520_ok,t60521_ok,t60522_ok,t60523_ok]
  decide +kernel
def t30858 : CertTree := (.branch false t60514 [(2,t60515),(6,t60516),(7,t60517),(8,t60518)])
theorem t30858_ok : checkTreeNode 11 72 8 [4,1,0,6,7,2,0,0,0,3] [] [] t30858 = true := by
  dsimp only [t30858, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t60514_ok,t60515_ok,t60516_ok,t60517_ok,t60518_ok]
  decide +kernel
def t30857 : CertTree := (.dual 2 [(1,p 0x5513c7398314a)] [])
theorem t30857_ok : checkTreeNode 11 72 8 [4,1,7,6,0,2,0,0,0,3] [] [] t30857 = true := by
  decide +kernel
def t30856 : CertTree := (.dual 30 [(1,p 0x1555528e622394834518828c2),(2,p 0x1555520e61e31482c418820c2),(2,p 0x1554f1ce61a29481c318818c2),(1,p 0x14948739c294a)] [])
theorem t30856_ok : checkTreeNode 11 72 8 [4,1,0,6,0,2,0,0,0,3] [7] [] t30856 = true := by
  decide +kernel
def t12848 : CertTree := (.branch false t30862 [(2,t30863),(3,t30864),(6,t30865),(7,t30866),(8,t30867)])
theorem t12848_ok : checkTreeNode 11 72 7 [4,1,0,0,6,2,0,0,0,3] [] [] t12848 = true := by
  dsimp only [t12848, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t30862_ok,t30863_ok,t30864_ok,t30865_ok,t30866_ok,t30867_ok]
  decide +kernel
def t12847 : CertTree := (.branch false t30856 [(2,t30857),(4,t30858),(6,t30859),(7,t30860),(8,t30861)])
theorem t12847_ok : checkTreeNode 11 72 7 [4,1,0,6,0,2,0,0,0,3] [] [] t12847 = true := by
  dsimp only [t12847, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t30856_ok,t30857_ok,t30858_ok,t30859_ok,t30860_ok,t30861_ok]
  decide +kernel
end Pure11L72
