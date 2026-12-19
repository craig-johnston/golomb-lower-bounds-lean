import Pure11L72C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000

namespace Pure11L72
open LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge
open LeapsInBounds.Golomb
def t229465 : CertTree := (.conflictDup 0 4 7 10)
theorem t229465_ok : checkTreeNode 11 72 17 [5,1,9,8,12,2,11,16,3,4] [] [] t229465 = true := by
  decide +kernel
def t229464 : CertTree := (.dual 30 [(1,p 0xa94838a418420a),(2,p 0x54a41c420c),(2,p 0x5210)] [])
theorem t229464_ok : checkTreeNode 11 72 17 [5,1,9,8,12,2,11,0,3,4] [16] [] t229464 = true := by
  decide +kernel
def t227624 : CertTree := (.branch false t229464 [(7,t229465)])
theorem t227624_ok : checkTreeNode 11 72 16 [5,1,9,8,12,2,11,0,3,4] [] [] t227624 = true := by
  dsimp only [t227624, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t229464_ok,t229465_ok]
  decide +kernel
def t224187 : CertTree := (.conflictDup 1 4 7 10)
theorem t224187_ok : checkTreeNode 11 72 15 [5,1,11,9,13,2,8,14,3,4] [] [] t224187 = true := by
  decide +kernel
def t224186 : CertTree := (.dual 30 [(1,p 0xa94838a418420a),(2,p 0x54a41c420c),(2,p 0x5210)] [])
theorem t224186_ok : checkTreeNode 11 72 15 [5,1,11,9,13,2,8,0,3,4] [14] [] t224186 = true := by
  decide +kernel
def t224185 : CertTree := (.conflictDup 2 4 6 9)
theorem t224185_ok : checkTreeNode 11 72 15 [5,1,14,11,8,2,13,9,3,4] [] [] t224185 = true := by
  decide +kernel
def t224184 : CertTree := (.dual 30 [(1,p 0x34518828c2),(2,p 0x2c418820c2),(2,p 0x1c318818c2)] [])
theorem t224184_ok : checkTreeNode 11 72 15 [5,1,0,11,8,2,13,9,3,4] [14] [] t224184 = true := by
  decide +kernel
def t224183 : CertTree := (.conflictDup 0 3 7 10)
theorem t224183_ok : checkTreeNode 11 72 15 [5,1,14,8,9,2,10,13,3,4] [] [] t224183 = true := by
  decide +kernel
def t224182 : CertTree := (.dual 30 [(1,p 0x34518828c2),(2,p 0x2c418820c2),(2,p 0x1c318818c2)] [])
theorem t224182_ok : checkTreeNode 11 72 15 [5,1,0,8,9,2,10,13,3,4] [14] [] t224182 = true := by
  decide +kernel
def t224181 : CertTree := (.advance 0 3 t227624)
theorem t224181_ok : checkTreeNode 11 72 15 [5,1,9,8,12,2,11,0,3,4] [] [] t224181 = true := by
  dsimp only [t224181, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t227624_ok]
  decide +kernel
def t216133 : CertTree := (.conflictDup 5 7 7 10)
theorem t216133_ok : checkTreeNode 11 72 14 [5,1,0,9,10,2,13,8,3,4] [] [] t216133 = true := by
  decide +kernel
def t216132 : CertTree := (.conflictDup 0 3 3 5)
theorem t216132_ok : checkTreeNode 11 72 14 [5,1,13,9,10,2,0,8,3,4] [] [] t216132 = true := by
  decide +kernel
def t216131 : CertTree := (.dual 5 [(1,p 0x2641cc24318818c2)] [])
theorem t216131_ok : checkTreeNode 11 72 14 [5,1,0,9,10,2,0,8,3,4] [13] [] t216131 = true := by
  decide +kernel
def t216130 : CertTree := (.conflictDup 3 5 6 8)
theorem t216130_ok : checkTreeNode 11 72 14 [5,1,0,12,9,2,8,13,3,4] [] [] t216130 = true := by
  decide +kernel
def t216129 : CertTree := (.conflictDup 0 3 4 7)
theorem t216129_ok : checkTreeNode 11 72 14 [5,1,13,12,9,2,8,0,3,4] [] [] t216129 = true := by
  decide +kernel
def t216128 : CertTree := (.dual 1 [(1,p 0x4210)] [])
theorem t216128_ok : checkTreeNode 11 72 14 [5,1,0,12,9,2,8,0,3,4] [13] [] t216128 = true := by
  decide +kernel
def t216127 : CertTree := (.conflictDup 2 4 7 10)
theorem t216127_ok : checkTreeNode 11 72 14 [5,1,11,9,0,2,8,13,3,4] [] [] t216127 = true := by
  decide +kernel
def t216126 : CertTree := (.branch false t224186 [(7,t224187)])
theorem t216126_ok : checkTreeNode 11 72 14 [5,1,11,9,13,2,8,0,3,4] [] [] t216126 = true := by
  dsimp only [t216126, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t224186_ok,t224187_ok]
  decide +kernel
def t216125 : CertTree := (.dual 30 [(1,p 0x1529071483111ca40c51852882942),(2,p 0x54a41c420c3c62902946),(2,p 0x29081a2948),(1,p 0x294a)] [])
theorem t216125_ok : checkTreeNode 11 72 14 [5,1,11,9,0,2,8,0,3,4] [13] [] t216125 = true := by
  decide +kernel
def t216124 : CertTree := (.branch false t224184 [(2,t224185)])
theorem t216124_ok : checkTreeNode 11 72 14 [5,1,0,11,8,2,13,9,3,4] [] [] t216124 = true := by
  dsimp only [t216124, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t224184_ok,t224185_ok]
  decide +kernel
def t216123 : CertTree := (.conflictDup 0 3 3 5)
theorem t216123_ok : checkTreeNode 11 72 14 [5,1,13,11,8,2,0,9,3,4] [] [] t216123 = true := by
  decide +kernel
def t216122 : CertTree := (.dual 4 [(1,p 0x2241cc1c318818c2)] [])
theorem t216122_ok : checkTreeNode 11 72 14 [5,1,0,11,8,2,0,9,3,4] [13] [] t216122 = true := by
  decide +kernel
def t216121 : CertTree := (.conflictDup 3 5 7 10)
theorem t216121_ok : checkTreeNode 11 72 14 [5,1,0,12,8,2,9,13,3,4] [] [] t216121 = true := by
  decide +kernel
def t216120 : CertTree := (.conflictDup 0 3 4 7)
theorem t216120_ok : checkTreeNode 11 72 14 [5,1,13,12,8,2,9,0,3,4] [] [] t216120 = true := by
  decide +kernel
def t216119 : CertTree := (.dual 1 [(1,p 0x4210)] [])
theorem t216119_ok : checkTreeNode 11 72 14 [5,1,0,12,8,2,9,0,3,4] [13] [] t216119 = true := by
  decide +kernel
def t216118 : CertTree := (.conflictDup 3 6 7 10)
theorem t216118_ok : checkTreeNode 11 72 14 [5,1,0,8,10,2,9,13,3,4] [] [] t216118 = true := by
  decide +kernel
def t216117 : CertTree := (.conflictDup 2 4 4 7)
theorem t216117_ok : checkTreeNode 11 72 14 [5,1,13,8,10,2,9,0,3,4] [] [] t216117 = true := by
  decide +kernel
def t216116 : CertTree := (.dual 30 [(1,p 0xa94838a418420a34518828c2),(2,p 0x54a41c420c2c418820c2),(2,p 0x52101c318818c2)] [])
theorem t216116_ok : checkTreeNode 11 72 14 [5,1,0,8,10,2,9,0,3,4] [13] [] t216116 = true := by
  decide +kernel
def t216115 : CertTree := (.branch false t224182 [(2,t224183)])
theorem t216115_ok : checkTreeNode 11 72 14 [5,1,0,8,9,2,10,13,3,4] [] [] t216115 = true := by
  dsimp only [t216115, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t224182_ok,t224183_ok]
  decide +kernel
def t216114 : CertTree := (.conflictDup 2 4 4 7)
theorem t216114_ok : checkTreeNode 11 72 14 [5,1,13,8,9,2,10,0,3,4] [] [] t216114 = true := by
  decide +kernel
def t216113 : CertTree := (.dual 30 [(1,p 0xa94838a418420a34518828c2),(2,p 0x54a41c420c2c418820c2),(2,p 0x52101c318818c2)] [])
theorem t216113_ok : checkTreeNode 11 72 14 [5,1,0,8,9,2,10,0,3,4] [13] [] t216113 = true := by
  decide +kernel
def t216112 : CertTree := (.advance 4 6 t224181)
theorem t216112_ok : checkTreeNode 11 72 14 [5,1,9,8,12,2,11,0,3,4] [] [] t216112 = true := by
  dsimp only [t216112, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t224181_ok]
  decide +kernel
def t199653 : CertTree := (.branch false t216131 [(2,t216132),(6,t216133)])
theorem t199653_ok : checkTreeNode 11 72 13 [5,1,0,9,10,2,0,8,3,4] [] [] t199653 = true := by
  dsimp only [t199653, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t216131_ok,t216132_ok,t216133_ok]
  decide +kernel
def t199652 : CertTree := (.conflictDup 4 7 7 10)
theorem t199652_ok : checkTreeNode 11 72 13 [5,1,0,0,9,2,8,12,3,4] [] [] t199652 = true := by
  decide +kernel
def t199651 : CertTree := (.branch false t216128 [(2,t216129),(7,t216130)])
theorem t199651_ok : checkTreeNode 11 72 13 [5,1,0,12,9,2,8,0,3,4] [] [] t199651 = true := by
  dsimp only [t199651, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t216128_ok,t216129_ok,t216130_ok]
  decide +kernel
def t199650 : CertTree := (.dual 2 [(1,p 0x94202108)] [])
theorem t199650_ok : checkTreeNode 11 72 13 [5,1,12,0,9,2,8,0,3,4] [] [] t199650 = true := by
  decide +kernel
def t199649 : CertTree := (.dual 30 [(1,p 0x2a520e290610828f34518828c2),(2,p 0x15290710830d2c418820c2),(2,p 0x14840b1c318818c2),(1,p 0x2108)] [])
theorem t199649_ok : checkTreeNode 11 72 13 [5,1,0,0,9,2,8,0,3,4] [12] [] t199649 = true := by
  decide +kernel
def t199648 : CertTree := (.conflictDup 4 6 7 9)
theorem t199648_ok : checkTreeNode 11 72 13 [5,1,0,9,12,2,8,11,3,4] [] [] t199648 = true := by
  decide +kernel
def t199647 : CertTree := (.conflictDup 0 3 7 10)
theorem t199647_ok : checkTreeNode 11 72 13 [5,1,12,9,0,2,8,11,3,4] [] [] t199647 = true := by
  decide +kernel
def t199646 : CertTree := (.dual 30 [(1,p 0x22394834518828c2),(2,p 0x1e31482c418820c2),(2,p 0x1a29481c318818c2),(1,p 0x294a)] [])
theorem t199646_ok : checkTreeNode 11 72 13 [5,1,0,9,0,2,8,11,3,4] [12] [] t199646 = true := by
  decide +kernel
def t199645 : CertTree := (.conflictDup 3 5 6 8)
theorem t199645_ok : checkTreeNode 11 72 13 [5,1,0,9,11,2,8,12,3,4] [] [] t199645 = true := by
  decide +kernel
def t199644 : CertTree := (.conflictDup 2 4 4 7)
theorem t199644_ok : checkTreeNode 11 72 13 [5,1,12,9,11,2,8,0,3,4] [] [] t199644 = true := by
  decide +kernel
def t199643 : CertTree := (.dual 30 [(1,p 0xa94838a418420a34518828c2),(2,p 0x54a41c420c2c418820c2),(2,p 0x52101c318818c2)] [])
theorem t199643_ok : checkTreeNode 11 72 13 [5,1,0,9,11,2,8,0,3,4] [12] [] t199643 = true := by
  decide +kernel
def t199642 : CertTree := (.branch false t216125 [(4,t216126),(7,t216127)])
theorem t199642_ok : checkTreeNode 11 72 13 [5,1,11,9,0,2,8,0,3,4] [] [] t199642 = true := by
  dsimp only [t199642, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t216125_ok,t216126_ok,t216127_ok]
  decide +kernel
def t199641 : CertTree := (.branch false t216122 [(2,t216123),(6,t216124)])
theorem t199641_ok : checkTreeNode 11 72 13 [5,1,0,11,8,2,0,9,3,4] [] [] t199641 = true := by
  dsimp only [t199641, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t216122_ok,t216123_ok,t216124_ok]
  decide +kernel
def t199640 : CertTree := (.conflictDup 4 7 7 10)
theorem t199640_ok : checkTreeNode 11 72 13 [5,1,0,0,8,2,9,12,3,4] [] [] t199640 = true := by
  decide +kernel
def t199639 : CertTree := (.branch false t216119 [(2,t216120),(7,t216121)])
theorem t199639_ok : checkTreeNode 11 72 13 [5,1,0,12,8,2,9,0,3,4] [] [] t199639 = true := by
  dsimp only [t199639, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t216119_ok,t216120_ok,t216121_ok]
  decide +kernel
def t199638 : CertTree := (.dual 2 [(1,p 0x94202108)] [])
theorem t199638_ok : checkTreeNode 11 72 13 [5,1,12,0,8,2,9,0,3,4] [] [] t199638 = true := by
  decide +kernel
def t199637 : CertTree := (.dual 30 [(1,p 0x2a520e290610828f34518828c2),(2,p 0x15290710830d2c418820c2),(2,p 0x14840b1c318818c2),(1,p 0x2108)] [])
theorem t199637_ok : checkTreeNode 11 72 13 [5,1,0,0,8,2,9,0,3,4] [12] [] t199637 = true := by
  decide +kernel
def t199636 : CertTree := (.conflictDup 5 7 7 9)
theorem t199636_ok : checkTreeNode 11 72 13 [5,1,0,9,8,2,12,11,3,4] [] [] t199636 = true := by
  decide +kernel
def t199635 : CertTree := (.conflictDup 0 3 7 10)
theorem t199635_ok : checkTreeNode 11 72 13 [5,1,12,9,8,2,0,11,3,4] [] [] t199635 = true := by
  decide +kernel
def t199634 : CertTree := (.dual 30 [(1,p 0xa94730839439c834518828c2),(2,p 0x54839839ca2c418820c2),(2,p 0x1e39cc1c318818c2),(1,p 0x39ce)] [])
theorem t199634_ok : checkTreeNode 11 72 13 [5,1,0,9,8,2,0,11,3,4] [12] [] t199634 = true := by
  decide +kernel
def t199633 : CertTree := (.conflictDup 3 6 7 10)
theorem t199633_ok : checkTreeNode 11 72 13 [5,1,0,9,8,2,11,12,3,4] [] [] t199633 = true := by
  decide +kernel
def t199632 : CertTree := (.conflictDup 1 3 5 7)
theorem t199632_ok : checkTreeNode 11 72 13 [5,1,12,9,8,2,11,0,3,4] [] [] t199632 = true := by
  decide +kernel
def t199631 : CertTree := (.dual 30 [(1,p 0xa94838a418420a34518828c2),(2,p 0x54a41c420c2c418820c2),(2,p 0x52101c318818c2)] [])
theorem t199631_ok : checkTreeNode 11 72 13 [5,1,0,9,8,2,11,0,3,4] [12] [] t199631 = true := by
  decide +kernel
def t199630 : CertTree := (.conflictDup 3 6 6 9)
theorem t199630_ok : checkTreeNode 11 72 13 [5,1,0,8,12,2,9,10,3,4] [] [] t199630 = true := by
  decide +kernel
def t199629 : CertTree := (.conflictDup 1 3 7 9)
theorem t199629_ok : checkTreeNode 11 72 13 [5,1,12,8,0,2,9,10,3,4] [] [] t199629 = true := by
  decide +kernel
def t199628 : CertTree := (.dual 30 [(1,p 0x22394834518828c2),(2,p 0x1e31482c418820c2),(2,p 0x1a29481c318818c2),(1,p 0x294a)] [])
theorem t199628_ok : checkTreeNode 11 72 13 [5,1,0,8,0,2,9,10,3,4] [12] [] t199628 = true := by
  decide +kernel
def t199627 : CertTree := (.branch false t216116 [(2,t216117),(7,t216118)])
theorem t199627_ok : checkTreeNode 11 72 13 [5,1,0,8,10,2,9,0,3,4] [] [] t199627 = true := by
  dsimp only [t199627, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t216116_ok,t216117_ok,t216118_ok]
  decide +kernel
def t199626 : CertTree := (.branch false t216113 [(2,t216114),(7,t216115)])
theorem t199626_ok : checkTreeNode 11 72 13 [5,1,0,8,9,2,10,0,3,4] [] [] t199626 = true := by
  dsimp only [t199626, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t216113_ok,t216114_ok,t216115_ok]
  decide +kernel
def t199625 : CertTree := (.conflictDup 0 3 7 9)
theorem t199625_ok : checkTreeNode 11 72 13 [5,1,9,8,0,2,11,12,3,4] [] [] t199625 = true := by
  decide +kernel
def t199624 : CertTree := (.advance 5 7 t216112)
theorem t199624_ok : checkTreeNode 11 72 13 [5,1,9,8,12,2,11,0,3,4] [] [] t199624 = true := by
  dsimp only [t199624, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t216112_ok]
  decide +kernel
def t199623 : CertTree := (.dual 30 [(1,p 0x1529071483111ca40c51852882942),(2,p 0x54a41c420c3c62902946),(2,p 0x29081a2948),(1,p 0x294a)] [])
theorem t199623_ok : checkTreeNode 11 72 13 [5,1,9,8,0,2,11,0,3,4] [12] [] t199623 = true := by
  decide +kernel
def t172409 : CertTree := (.advance 4 6 t199653)
theorem t172409_ok : checkTreeNode 11 72 12 [5,1,0,9,10,2,0,8,3,4] [] [] t172409 = true := by
  dsimp only [t172409, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t199653_ok]
  decide +kernel
def t172408 : CertTree := (.branch false t199649 [(2,t199650),(3,t199651),(7,t199652)])
theorem t172408_ok : checkTreeNode 11 72 12 [5,1,0,0,9,2,8,0,3,4] [] [] t172408 = true := by
  dsimp only [t172408, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t199649_ok,t199650_ok,t199651_ok,t199652_ok]
  decide +kernel
def t172407 : CertTree := (.branch false t199646 [(2,t199647),(4,t199648)])
theorem t172407_ok : checkTreeNode 11 72 12 [5,1,0,9,0,2,8,11,3,4] [] [] t172407 = true := by
  dsimp only [t172407, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t199646_ok,t199647_ok,t199648_ok]
  decide +kernel
def t172406 : CertTree := (.branch false t199643 [(2,t199644),(7,t199645)])
theorem t172406_ok : checkTreeNode 11 72 12 [5,1,0,9,11,2,8,0,3,4] [] [] t172406 = true := by
  dsimp only [t172406, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t199643_ok,t199644_ok,t199645_ok]
  decide +kernel
def t172405 : CertTree := (.advance 1 3 t199642)
theorem t172405_ok : checkTreeNode 11 72 12 [5,1,11,9,0,2,8,0,3,4] [] [] t172405 = true := by
  dsimp only [t172405, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t199642_ok]
  decide +kernel
def t172404 : CertTree := (.dual 30 [(1,p 0x2a520e290622394834518828c2),(2,p 0x2a520e21061e31482c418820c2),(2,p 0x29081a29481c318818c2),(1,p 0x294a)] [])
theorem t172404_ok : checkTreeNode 11 72 12 [5,1,0,9,0,2,8,0,3,4] [11] [] t172404 = true := by
  decide +kernel
def t172403 : CertTree := (.dual 2 [(1,p 0x48e18c4),(1,p 0x2108)] [])
theorem t172403_ok : checkTreeNode 11 72 12 [5,1,0,0,8,2,11,9,3,4] [] [] t172403 = true := by
  decide +kernel
def t172402 : CertTree := (.advance 7 9 t199641)
theorem t172402_ok : checkTreeNode 11 72 12 [5,1,0,11,8,2,0,9,3,4] [] [] t172402 = true := by
  dsimp only [t172402, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t199641_ok]
  decide +kernel
def t172401 : CertTree := (.conflictDup 1 3 7 9)
theorem t172401_ok : checkTreeNode 11 72 12 [5,1,11,0,8,2,0,9,3,4] [] [] t172401 = true := by
  decide +kernel
def t172400 : CertTree := (.dual 30 [(1,p 0x1528e610728f34518828c2),(2,p 0x1520e60e728d2c418820c2),(2,p 0x78e730b1c318818c2),(1,p 0x739c2108)] [])
theorem t172400_ok : checkTreeNode 11 72 12 [5,1,0,0,8,2,0,9,3,4] [11] [] t172400 = true := by
  decide +kernel
def t172399 : CertTree := (.branch false t199637 [(2,t199638),(3,t199639),(7,t199640)])
theorem t172399_ok : checkTreeNode 11 72 12 [5,1,0,0,8,2,9,0,3,4] [] [] t172399 = true := by
  dsimp only [t172399, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t199637_ok,t199638_ok,t199639_ok,t199640_ok]
  decide +kernel
def t172398 : CertTree := (.branch false t199634 [(2,t199635),(6,t199636)])
theorem t172398_ok : checkTreeNode 11 72 12 [5,1,0,9,8,2,0,11,3,4] [] [] t172398 = true := by
  dsimp only [t172398, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t199634_ok,t199635_ok,t199636_ok]
  decide +kernel
def t172397 : CertTree := (.branch false t199631 [(2,t199632),(7,t199633)])
theorem t172397_ok : checkTreeNode 11 72 12 [5,1,0,9,8,2,11,0,3,4] [] [] t172397 = true := by
  dsimp only [t172397, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t199631_ok,t199632_ok,t199633_ok]
  decide +kernel
def t172396 : CertTree := (.conflictDup 0 3 3 5)
theorem t172396_ok : checkTreeNode 11 72 12 [5,1,11,9,8,2,0,0,3,4] [] [] t172396 = true := by
  decide +kernel
def t172395 : CertTree := (.dual 30 [(1,p 0x2aa94730839439c834518828c2),(2,p 0x1554839839ca2c418820c2),(2,p 0xa9e39cc1c318818c2),(1,p 0x39ce)] [])
theorem t172395_ok : checkTreeNode 11 72 12 [5,1,0,9,8,2,0,0,3,4] [11] [] t172395 = true := by
  decide +kernel
def t172394 : CertTree := (.branch false t199628 [(2,t199629),(4,t199630)])
theorem t172394_ok : checkTreeNode 11 72 12 [5,1,0,8,0,2,9,10,3,4] [] [] t172394 = true := by
  dsimp only [t172394, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t199628_ok,t199629_ok,t199630_ok]
  decide +kernel
def t172393 : CertTree := (.advance 4 6 t199627)
theorem t172393_ok : checkTreeNode 11 72 12 [5,1,0,8,10,2,9,0,3,4] [] [] t172393 = true := by
  dsimp only [t172393, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t199627_ok]
  decide +kernel
def t172392 : CertTree := (.advance 5 7 t199626)
theorem t172392_ok : checkTreeNode 11 72 12 [5,1,0,8,9,2,10,0,3,4] [] [] t172392 = true := by
  dsimp only [t172392, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t199626_ok]
  decide +kernel
def t172391 : CertTree := (.conflictDup 1 4 7 10)
theorem t172391_ok : checkTreeNode 11 72 12 [5,1,9,8,0,2,0,11,3,4] [] [] t172391 = true := by
  decide +kernel
def t172390 : CertTree := (.branch false t199623 [(4,t199624),(7,t199625)])
theorem t172390_ok : checkTreeNode 11 72 12 [5,1,9,8,0,2,11,0,3,4] [] [] t172390 = true := by
  dsimp only [t172390, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t199623_ok,t199624_ok,t199625_ok]
  decide +kernel
def t172389 : CertTree := (.dual 2 [(1,p 0x99e39cc)] [])
theorem t172389_ok : checkTreeNode 11 72 12 [5,1,9,8,11,2,0,0,3,4] [] [] t172389 = true := by
  decide +kernel
def t172388 : CertTree := (.dual 30 [(1,p 0x2aa9473111ca40c51852882942),(2,p 0xaaa41cc3c62902946),(2,p 0x54f1ce61a2948),(1,p 0x739c294a)] [])
theorem t172388_ok : checkTreeNode 11 72 12 [5,1,9,8,0,2,0,0,3,4] [11] [] t172388 = true := by
  decide +kernel
def t137418 : CertTree := (.dual 3 [(1,p 0x2239cc24420c2104)] [])
theorem t137418_ok : checkTreeNode 11 72 11 [7,1,4,0,9,2,0,6,10,3] [] [] t137418 = true := by
  decide +kernel
def t137417 : CertTree := (.conflictDup 0 3 5 7)
theorem t137417_ok : checkTreeNode 11 72 11 [7,1,4,0,9,2,10,6,0,3] [] [] t137417 = true := by
  decide +kernel
def t137416 : CertTree := (.dual 30 [(1,p 0x54a4a0a94730839439c8),(2,p 0x2a525054839839ca),(2,p 0x1529281e39cc),(1,p 0xa4a439ce)] [])
theorem t137416_ok : checkTreeNode 11 72 11 [7,1,4,10,9,2,0,6,0,3] [] [] t137416 = true := by
  decide +kernel
def t137415 : CertTree := (.dual 30 [(1,p 0x54a4a0a94730839478c41852082902),(2,p 0x54a4a0a90730739468a41842082102),(2,p 0x2a52503c73982908),(1,p 0x14948739c2108)] [])
theorem t137415_ok : checkTreeNode 11 72 11 [7,1,4,0,9,2,0,6,0,3] [10] [] t137415 = true := by
  decide +kernel
def t137301 : CertTree := (.dual 5 [(1,p 0x1e314824418818c2)] [])
theorem t137301_ok : checkTreeNode 11 72 11 [5,1,0,9,0,2,10,8,3,4] [] [] t137301 = true := by
  decide +kernel
def t137300 : CertTree := (.advance 7 9 t172409)
theorem t137300_ok : checkTreeNode 11 72 11 [5,1,0,9,10,2,0,8,3,4] [] [] t137300 = true := by
  dsimp only [t137300, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t172409_ok]
  decide +kernel
def t137299 : CertTree := (.conflictDup 1 3 7 9)
theorem t137299_ok : checkTreeNode 11 72 11 [5,1,10,9,0,2,0,8,3,4] [] [] t137299 = true := by
  decide +kernel
def t137298 : CertTree := (.dual 30 [(1,p 0x1528e622394834518828c2),(2,p 0x1520e61e31482c418820c2),(2,p 0xf1ce61a29481c318818c2),(1,p 0x739c294a)] [])
theorem t137298_ok : checkTreeNode 11 72 11 [5,1,0,9,0,2,0,8,3,4] [10] [] t137298 = true := by
  decide +kernel
def t137297 : CertTree := (.advance 4 6 t172408)
theorem t137297_ok : checkTreeNode 11 72 11 [5,1,0,0,9,2,8,0,3,4] [] [] t137297 = true := by
  dsimp only [t137297, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t172408_ok]
  decide +kernel
def t137296 : CertTree := (.branch false t172404 [(2,t172405),(4,t172406),(7,t172407)])
theorem t137296_ok : checkTreeNode 11 72 11 [5,1,0,9,0,2,8,0,3,4] [] [] t137296 = true := by
  dsimp only [t137296, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t172404_ok,t172405_ok,t172406_ok,t172407_ok]
  decide +kernel
def t137295 : CertTree := (.branch false t172400 [(2,t172401),(3,t172402),(6,t172403)])
theorem t137295_ok : checkTreeNode 11 72 11 [5,1,0,0,8,2,0,9,3,4] [] [] t137295 = true := by
  dsimp only [t137295, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t172400_ok,t172401_ok,t172402_ok,t172403_ok]
  decide +kernel
def t137294 : CertTree := (.advance 5 7 t172399)
theorem t137294_ok : checkTreeNode 11 72 11 [5,1,0,0,8,2,9,0,3,4] [] [] t137294 = true := by
  dsimp only [t137294, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t172399_ok]
  decide +kernel
def t137293 : CertTree := (.branch false t172395 [(2,t172396),(6,t172397),(7,t172398)])
theorem t137293_ok : checkTreeNode 11 72 11 [5,1,0,9,8,2,0,0,3,4] [] [] t137293 = true := by
  dsimp only [t137293, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t172395_ok,t172396_ok,t172397_ok,t172398_ok]
  decide +kernel
def t137292 : CertTree := (.conflictDup 5 7 7 9)
theorem t137292_ok : checkTreeNode 11 72 11 [5,1,0,8,0,2,10,9,3,4] [] [] t137292 = true := by
  decide +kernel
def t137291 : CertTree := (.conflictDup 4 6 7 9)
theorem t137291_ok : checkTreeNode 11 72 11 [5,1,0,8,10,2,0,9,3,4] [] [] t137291 = true := by
  decide +kernel
def t137290 : CertTree := (.conflictDup 0 3 7 10)
theorem t137290_ok : checkTreeNode 11 72 11 [5,1,10,8,0,2,0,9,3,4] [] [] t137290 = true := by
  decide +kernel
def t137289 : CertTree := (.dual 30 [(1,p 0x1528e622394834518828c2),(2,p 0x1520e61e31482c418820c2),(2,p 0xf1ce61a29481c318818c2),(1,p 0x739c294a)] [])
theorem t137289_ok : checkTreeNode 11 72 11 [5,1,0,8,0,2,0,9,3,4] [10] [] t137289 = true := by
  decide +kernel
def t137288 : CertTree := (.advance 5 7 t172394)
theorem t137288_ok : checkTreeNode 11 72 11 [5,1,0,8,0,2,9,10,3,4] [] [] t137288 = true := by
  dsimp only [t137288, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t172394_ok]
  decide +kernel
def t137287 : CertTree := (.advance 5 7 t172393)
theorem t137287_ok : checkTreeNode 11 72 11 [5,1,0,8,10,2,9,0,3,4] [] [] t137287 = true := by
  dsimp only [t137287, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t172393_ok]
  decide +kernel
def t137286 : CertTree := (.conflictDup 1 3 5 7)
theorem t137286_ok : checkTreeNode 11 72 11 [5,1,10,8,0,2,9,0,3,4] [] [] t137286 = true := by
  decide +kernel
def t137285 : CertTree := (.dual 30 [(1,p 0x2a520e290622394834518828c2),(2,p 0x2a520e21061e31482c418820c2),(2,p 0x29081a29481c318818c2),(1,p 0x294a)] [])
theorem t137285_ok : checkTreeNode 11 72 11 [5,1,0,8,0,2,9,0,3,4] [10] [] t137285 = true := by
  decide +kernel
def t137284 : CertTree := (.conflictDup 3 5 7 10)
theorem t137284_ok : checkTreeNode 11 72 11 [5,1,0,8,9,2,0,10,3,4] [] [] t137284 = true := by
  decide +kernel
def t137283 : CertTree := (.advance 4 6 t172392)
theorem t137283_ok : checkTreeNode 11 72 11 [5,1,0,8,9,2,10,0,3,4] [] [] t137283 = true := by
  dsimp only [t137283, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t172392_ok]
  decide +kernel
def t137282 : CertTree := (.conflictDup 1 3 4 6)
theorem t137282_ok : checkTreeNode 11 72 11 [5,1,10,8,9,2,0,0,3,4] [] [] t137282 = true := by
  decide +kernel
def t137281 : CertTree := (.dual 30 [(1,p 0x2aa94730839439c834518828c2),(2,p 0x1554839839ca2c418820c2),(2,p 0xa9e39cc1c318818c2),(1,p 0x39ce)] [])
theorem t137281_ok : checkTreeNode 11 72 11 [5,1,0,8,9,2,0,0,3,4] [10] [] t137281 = true := by
  decide +kernel
def t137280 : CertTree := (.branch false t172388 [(4,t172389),(6,t172390),(7,t172391)])
theorem t137280_ok : checkTreeNode 11 72 11 [5,1,9,8,0,2,0,0,3,4] [] [] t137280 = true := by
  dsimp only [t137280, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t172388_ok,t172389_ok,t172390_ok,t172391_ok]
  decide +kernel
def t98551 : CertTree := (.conflictDup 0 3 8 10)
theorem t98551_ok : checkTreeNode 11 72 10 [7,1,4,0,0,2,0,6,9,3] [] [] t98551 = true := by
  decide +kernel
def t98550 : CertTree := (.dual 4 [(1,p 0xa92940d24420c2104),(1,p 0x25291a2108)] [])
theorem t98550_ok : checkTreeNode 11 72 10 [7,1,4,0,0,2,9,6,0,3] [] [] t98550 = true := by
  decide +kernel
def t98549 : CertTree := (.branch false t137415 [(3,t137416),(6,t137417),(8,t137418)])
theorem t98549_ok : checkTreeNode 11 72 10 [7,1,4,0,9,2,0,6,0,3] [] [] t98549 = true := by
  dsimp only [t98549, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t137415_ok,t137416_ok,t137417_ok,t137418_ok]
  decide +kernel
def t98548 : CertTree := (.dual 2 [(1,p 0x52523c7398314a)] [])
theorem t98548_ok : checkTreeNode 11 72 10 [7,1,4,9,0,2,0,6,0,3] [] [] t98548 = true := by
  decide +kernel
def t98547 : CertTree := (.dual 30 [(1,p 0xa94941528e62278c41852082902),(2,p 0xa94941520e61e68a41842082102),(2,p 0xa94940f1ce61a2908),(1,p 0x52521ce7162108)] [])
theorem t98547_ok : checkTreeNode 11 72 10 [7,1,4,0,0,2,0,6,0,3] [9] [] t98547 = true := by
  decide +kernel
def t98458 : CertTree := (.conflictDup 5 7 7 9)
theorem t98458_ok : checkTreeNode 11 72 10 [5,1,0,0,0,2,9,8,3,4] [] [] t98458 = true := by
  decide +kernel
def t98457 : CertTree := (.conflictDup 4 6 7 9)
theorem t98457_ok : checkTreeNode 11 72 10 [5,1,0,0,9,2,0,8,3,4] [] [] t98457 = true := by
  decide +kernel
def t98456 : CertTree := (.branch false t137298 [(2,t137299),(4,t137300),(6,t137301)])
theorem t98456_ok : checkTreeNode 11 72 10 [5,1,0,9,0,2,0,8,3,4] [] [] t98456 = true := by
  dsimp only [t98456, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t137298_ok,t137299_ok,t137300_ok,t137301_ok]
  decide +kernel
def t98455 : CertTree := (.conflictDup 0 3 7 10)
theorem t98455_ok : checkTreeNode 11 72 10 [5,1,9,0,0,2,0,8,3,4] [] [] t98455 = true := by
  decide +kernel
def t98454 : CertTree := (.dual 30 [(1,p 0x2a51cc44f34518828c2),(2,p 0x2a41cc3cd2c418820c2),(2,p 0x1e39cc34b1c318818c2),(1,p 0x1ce7162108)] [])
theorem t98454_ok : checkTreeNode 11 72 10 [5,1,0,0,0,2,0,8,3,4] [9] [] t98454 = true := by
  decide +kernel
def t98453 : CertTree := (.dual 10002 [(952,p 0x44f24418820c2),(477,p 0x3cd24418820c2),(476,p 0x3491c318818c2)] [])
theorem t98453_ok : checkTreeNode 11 72 10 [5,1,0,0,0,2,8,9,3,4] [] [] t98453 = true := by
  decide +kernel
def t98452 : CertTree := (.advance 5 7 t137297)
theorem t98452_ok : checkTreeNode 11 72 10 [5,1,0,0,9,2,8,0,3,4] [] [] t98452 = true := by
  dsimp only [t98452, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t137297_ok]
  decide +kernel
def t98451 : CertTree := (.advance 5 7 t137296)
theorem t98451_ok : checkTreeNode 11 72 10 [5,1,0,9,0,2,8,0,3,4] [] [] t98451 = true := by
  dsimp only [t98451, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t137296_ok]
  decide +kernel
def t98450 : CertTree := (.conflictDup 1 3 5 7)
theorem t98450_ok : checkTreeNode 11 72 10 [5,1,9,0,0,2,8,0,3,4] [] [] t98450 = true := by
  decide +kernel
def t98449 : CertTree := (.dual 30 [(1,p 0x54a41c520c44f34518828c2),(2,p 0x54a41c420c3cd2c418820c2),(2,p 0x521034b1c318818c2),(1,p 0x162108)] [])
theorem t98449_ok : checkTreeNode 11 72 10 [5,1,0,0,0,2,8,0,3,4] [9] [] t98449 = true := by
  decide +kernel
def t98448 : CertTree := (.advance 4 6 t137295)
theorem t98448_ok : checkTreeNode 11 72 10 [5,1,0,0,8,2,0,9,3,4] [] [] t98448 = true := by
  dsimp only [t98448, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t137295_ok]
  decide +kernel
def t98447 : CertTree := (.advance 4 6 t137294)
theorem t98447_ok : checkTreeNode 11 72 10 [5,1,0,0,8,2,9,0,3,4] [] [] t98447 = true := by
  dsimp only [t98447, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t137294_ok]
  decide +kernel
def t98446 : CertTree := (.advance 4 6 t137293)
theorem t98446_ok : checkTreeNode 11 72 10 [5,1,0,9,8,2,0,0,3,4] [] [] t98446 = true := by
  dsimp only [t98446, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t137293_ok]
  decide +kernel
def t98445 : CertTree := (.conflictDup 1 3 4 6)
theorem t98445_ok : checkTreeNode 11 72 10 [5,1,9,0,8,2,0,0,3,4] [] [] t98445 = true := by
  decide +kernel
def t98444 : CertTree := (.dual 30 [(1,p 0x55528e610728f34518828c2),(2,p 0x55520e60e728d2c418820c2),(2,p 0x2a78e730b1c318818c2),(1,p 0x739c2108)] [])
theorem t98444_ok : checkTreeNode 11 72 10 [5,1,0,0,8,2,0,0,3,4] [9] [] t98444 = true := by
  decide +kernel
def t98443 : CertTree := (.branch false t137289 [(2,t137290),(4,t137291),(6,t137292)])
theorem t98443_ok : checkTreeNode 11 72 10 [5,1,0,8,0,2,0,9,3,4] [] [] t98443 = true := by
  dsimp only [t98443, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t137289_ok,t137290_ok,t137291_ok,t137292_ok]
  decide +kernel
def t98442 : CertTree := (.branch false t137285 [(2,t137286),(4,t137287),(7,t137288)])
theorem t98442_ok : checkTreeNode 11 72 10 [5,1,0,8,0,2,9,0,3,4] [] [] t98442 = true := by
  dsimp only [t98442, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t137285_ok,t137286_ok,t137287_ok,t137288_ok]
  decide +kernel
def t98441 : CertTree := (.branch false t137281 [(2,t137282),(6,t137283),(7,t137284)])
theorem t98441_ok : checkTreeNode 11 72 10 [5,1,0,8,9,2,0,0,3,4] [] [] t98441 = true := by
  dsimp only [t98441, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t137281_ok,t137282_ok,t137283_ok,t137284_ok]
  decide +kernel
def t98440 : CertTree := (.advance 1 3 t137280)
theorem t98440_ok : checkTreeNode 11 72 10 [5,1,9,8,0,2,0,0,3,4] [] [] t98440 = true := by
  dsimp only [t98440, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t137280_ok]
  decide +kernel
def t98439 : CertTree := (.dual 30 [(1,p 0x55528e622394834518828c2),(2,p 0x55520e61e31482c418820c2),(2,p 0x54f1ce61a29481c318818c2),(1,p 0x739c294a)] [])
theorem t98439_ok : checkTreeNode 11 72 10 [5,1,0,8,0,2,0,0,3,4] [9] [] t98439 = true := by
  decide +kernel
def t60573 : CertTree := (.branch false t98547 [(3,t98548),(4,t98549),(6,t98550),(8,t98551)])
theorem t60573_ok : checkTreeNode 11 72 9 [7,1,4,0,0,2,0,6,0,3] [] [] t60573 = true := by
  dsimp only [t60573, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t98547_ok,t98548_ok,t98549_ok,t98550_ok,t98551_ok]
  decide +kernel
def t60507 : CertTree := (.dual 30 [(1,p 0x44729068a310b),(2,p 0x3c62905883109),(2,p 0x3452903863107),(1,p 0xa5285),(9,p 0x3)] [])
theorem t60507_ok : checkTreeNode 11 72 9 [0,1,0,5,0,2,8,6,3,4] [] [] t60507 = true := by
  decide +kernel
def t60506 : CertTree := (.conflictDup 3 5 7 10)
theorem t60506_ok : checkTreeNode 11 72 9 [0,1,0,5,8,2,0,6,3,4] [] [] t60506 = true := by
  decide +kernel
def t60505 : CertTree := (.conflictDup 2 4 7 10)
theorem t60505_ok : checkTreeNode 11 72 9 [0,1,8,5,0,2,0,6,3,4] [] [] t60505 = true := by
  decide +kernel
def t60504 : CertTree := (.conflictDup 0 2 7 9)
theorem t60504_ok : checkTreeNode 11 72 9 [8,1,0,5,0,2,0,6,3,4] [] [] t60504 = true := by
  decide +kernel
def t60503 : CertTree := (.dual 30 [(1,p 0x2a51cc44729068a310b),(2,p 0x2a41cc3c62905883109),(2,p 0x1e39cc3452903863107),(1,p 0x1ce70a5285),(9,p 0x3)] [])
theorem t60503_ok : checkTreeNode 11 72 9 [0,1,0,5,0,2,0,6,3,4] [8] [] t60503 = true := by
  decide +kernel
def t60502 : CertTree := (.branch false t98454 [(2,t98455),(3,t98456),(4,t98457),(6,t98458)])
theorem t60502_ok : checkTreeNode 11 72 9 [5,1,0,0,0,2,0,8,3,4] [] [] t60502 = true := by
  dsimp only [t60502, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t98454_ok,t98455_ok,t98456_ok,t98457_ok,t98458_ok]
  decide +kernel
def t60501 : CertTree := (.branch false t98449 [(2,t98450),(3,t98451),(4,t98452),(7,t98453)])
theorem t60501_ok : checkTreeNode 11 72 9 [5,1,0,0,0,2,8,0,3,4] [] [] t60501 = true := by
  dsimp only [t60501, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t98449_ok,t98450_ok,t98451_ok,t98452_ok,t98453_ok]
  decide +kernel
def t60500 : CertTree := (.branch false t98444 [(2,t98445),(3,t98446),(6,t98447),(7,t98448)])
theorem t60500_ok : checkTreeNode 11 72 9 [5,1,0,0,8,2,0,0,3,4] [] [] t60500 = true := by
  dsimp only [t60500, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t98444_ok,t98445_ok,t98446_ok,t98447_ok,t98448_ok]
  decide +kernel
def t60499 : CertTree := (.branch false t98439 [(2,t98440),(4,t98441),(6,t98442),(7,t98443)])
theorem t60499_ok : checkTreeNode 11 72 9 [5,1,0,8,0,2,0,0,3,4] [] [] t60499 = true := by
  dsimp only [t60499, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t98439_ok,t98440_ok,t98441_ok,t98442_ok,t98443_ok]
  decide +kernel
def t60498 : CertTree := (.dual 2 [(1,p 0x4cf1ce61a2108),(1,p 0x2108)] [])
theorem t60498_ok : checkTreeNode 11 72 9 [5,1,8,0,0,2,0,0,3,4] [] [] t60498 = true := by
  decide +kernel
def t60497 : CertTree := (.dual 30 [(1,p 0xaaa51cc44f34518828c2),(2,p 0xaaa41cc3cd2c418820c2),(2,p 0xa9e39cc34b1c318818c2),(1,p 0x1ce7162108)] [])
theorem t60497_ok : checkTreeNode 11 72 9 [5,1,0,0,0,2,0,0,3,4] [8] [] t60497 = true := by
  decide +kernel
def t30891 : CertTree := (.dual 3 [(1,p 0x2239cc3491083084107)] [])
theorem t30891_ok : checkTreeNode 11 72 8 [0,1,4,0,0,2,0,6,7,3] [] [] t30891 = true := by
  decide +kernel
def t30890 : CertTree := (.dual 10005 [(556,p 0xa94940a49c524c44f1c830c4109),(1111,p 0x2a4a503c91083084107),(4444,p 0x3)] [])
theorem t30890_ok : checkTreeNode 11 72 8 [0,1,4,0,0,2,7,6,0,3] [] [] t30890 = true := by
  decide +kernel
def t30889 : CertTree := (.dual 9997 [(312,p 0xa94941528e612728d18830c410d),(313,p 0xa94941528e612728d18830c4109),(312,p 0xa94941528e610728d18830c4109),(938,p 0x149485)] [])
theorem t30889_ok : checkTreeNode 11 72 8 [0,1,4,0,7,2,0,6,0,3] [] [] t30889 = true := by
  decide +kernel
def t30888 : CertTree := (.dual 30 [(1,p 0xa94941528e622394818a30a510b),(2,p 0x54a4a0a90730f18a40a5189),(2,p 0x2a52503c739868a5207),(1,p 0x52521ce70a5285),(9,p 0x3)] [])
theorem t30888_ok : checkTreeNode 11 72 8 [0,1,4,7,0,2,0,6,0,3] [] [] t30888 = true := by
  decide +kernel
def t30887 : CertTree := (.advance 0 2 t60573)
theorem t30887_ok : checkTreeNode 11 72 8 [7,1,4,0,0,2,0,6,0,3] [] [] t30887 = true := by
  dsimp only [t30887, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t60573_ok]
  decide +kernel
def t30886 : CertTree := (.dual 30 [(1,p 0x1529282a51cc44f18830a410b),(2,p 0x1529282a41cc3cd1483084109),(2,p 0x2a52503c739868a4207),(1,p 0x14948739c5884205),(9,p 0x3)] [])
theorem t30886_ok : checkTreeNode 11 72 8 [0,1,4,0,0,2,0,6,0,3] [7] [] t30886 = true := by
  decide +kernel
def t30854 : CertTree := (.branch false t60503 [(0,t60504),(2,t60505),(4,t60506),(6,t60507)])
theorem t30854_ok : checkTreeNode 11 72 8 [0,1,0,5,0,2,0,6,3,4] [] [] t30854 = true := by
  dsimp only [t30854, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t60503_ok,t60504_ok,t60505_ok,t60506_ok,t60507_ok]
  decide +kernel
def t30853 : CertTree := (.branch false t60497 [(2,t60498),(3,t60499),(4,t60500),(6,t60501),(7,t60502)])
theorem t30853_ok : checkTreeNode 11 72 8 [5,1,0,0,0,2,0,0,3,4] [] [] t30853 = true := by
  dsimp only [t30853, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t60497_ok,t60498_ok,t60499_ok,t60500_ok,t60501_ok,t60502_ok]
  decide +kernel
def t12858 : CertTree := (.dual 10000 [(526,p 0xaaa49cc3cd18830c4109),(1579,p 0xa9e39cc3491083084107),(1053,p 0x44f1ce60c5287)] [])
theorem t12858_ok : checkTreeNode 11 72 7 [0,1,4,0,0,2,0,0,6,3] [] [] t12858 = true := by
  decide +kernel
def t12857 : CertTree := (.branch false t30886 [(0,t30887),(3,t30888),(4,t30889),(6,t30890),(8,t30891)])
theorem t12857_ok : checkTreeNode 11 72 7 [0,1,4,0,0,2,0,6,0,3] [] [] t12857 = true := by
  dsimp only [t12857, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t30886_ok,t30887_ok,t30888_ok,t30889_ok,t30890_ok,t30891_ok]
  decide +kernel
def t12856 : CertTree := (.dual 25 [(2,p 0x1554a41c520c44f18830c4109),(1,p 0x1554841c420c3c91083084107),(5,p 0x129485)] [])
theorem t12856_ok : checkTreeNode 11 72 7 [0,1,4,0,0,2,6,0,0,3] [] [] t12856 = true := by
  decide +kernel
def t12855 : CertTree := (.dual 10001 [(455,p 0x1555528e610728f18830c410b),(454,p 0x1555320e610728d18830a410b),(1818,p 0x2a88e7387)] [])
theorem t12855_ok : checkTreeNode 11 72 7 [0,1,4,0,6,2,0,0,0,3] [] [] t12855 = true := by
  decide +kernel
def t12854 : CertTree := (.dual 9999 [(833,p 0x1555524e61e314818a30a5109),(417,p 0xaaa990730d18a40c5189),(208,p 0xaaa88e730d14a40a5189),(625,p 0x29290e7383),(3542,p 0x3)] [])
theorem t12854_ok : checkTreeNode 11 72 7 [0,1,4,6,0,2,0,0,0,3] [] [] t12854 = true := by
  decide +kernel
def t12853 : CertTree := (.dual 10000 [(909,p 0x1555120e61e68841842082102),(909,p 0xaa678e730d24420c2104),(1818,p 0x1544f1ce61a2108),(1819,p 0x4210)] [])
theorem t12853_ok : checkTreeNode 11 72 7 [6,1,4,0,0,2,0,0,0,3] [] [] t12853 = true := by
  decide +kernel
def t12852 : CertTree := (.dual 30 [(1,p 0x2aaaa51cc44f18830a410b),(2,p 0x2aaaa41cc3cd1483084109),(2,p 0x5553c739868a4207),(1,p 0x14948739c5884205),(9,p 0x3)] [])
theorem t12852_ok : checkTreeNode 11 72 7 [0,1,4,0,0,2,0,0,0,3] [6] [] t12852 = true := by
  decide +kernel
def t12844 : CertTree := (.advance 8 10 t30854)
theorem t12844_ok : checkTreeNode 11 72 7 [0,1,0,5,0,2,0,6,3,4] [] [] t12844 = true := by
  dsimp only [t12844, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t30854_ok]
  decide +kernel
def t12843 : CertTree := (.dual 10000 [(556,p 0x54a41c520c3c729068c3109),(555,p 0x54a41c520c3c729058a3109),(2778,p 0x5)] [])
theorem t12843_ok : checkTreeNode 11 72 7 [0,1,0,5,0,2,6,0,3,4] [] [] t12843 = true := by
  decide +kernel
def t12842 : CertTree := (.dual 9999 [(571,p 0x55528e614728739068c310d),(858,p 0x2a78e73073943863107),(285,p 0x84203863105),(286,p 0x108405),(2857,p 0x3)] [])
theorem t12842_ok : checkTreeNode 11 72 7 [0,1,0,5,6,2,0,0,3,4] [] [] t12842 = true := by
  decide +kernel
def t12841 : CertTree := (.conflictDup 1 3 8 10)
theorem t12841_ok : checkTreeNode 11 72 7 [0,1,6,5,0,2,0,0,3,4] [] [] t12841 = true := by
  decide +kernel
def t12840 : CertTree := (.conflictDup 0 2 8 10)
theorem t12840_ok : checkTreeNode 11 72 7 [6,1,0,5,0,2,0,0,3,4] [] [] t12840 = true := by
  decide +kernel
def t12839 : CertTree := (.dual 30 [(1,p 0xaaa51cc44729068a310b),(2,p 0xaaa41cc3c62905883109),(2,p 0xa9e39cc3452903863107),(1,p 0x1ce70a5285),(9,p 0x3)] [])
theorem t12839_ok : checkTreeNode 11 72 7 [0,1,0,5,0,2,0,0,3,4] [6] [] t12839 = true := by
  decide +kernel
def t12838 : CertTree := (.advance 8 10 t30853)
theorem t12838_ok : checkTreeNode 11 72 7 [5,1,0,0,0,2,0,0,3,4] [] [] t12838 = true := by
  dsimp only [t12838, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t30853_ok]
  decide +kernel
def t4078 : CertTree := (.branch false t12852 [(0,t12853),(3,t12854),(4,t12855),(6,t12856),(7,t12857),(8,t12858)])
theorem t4078_ok : checkTreeNode 11 72 6 [0,1,4,0,0,2,0,0,0,3] [] [] t4078 = true := by
  dsimp only [t4078, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t12852_ok,t12853_ok,t12854_ok,t12855_ok,t12856_ok,t12857_ok,t12858_ok]
  decide +kernel
def t4076 : CertTree := (.dual 10002 [(1429,p 0x4c939869a4883107),(1428,p 0x739c6923863105),(714,p 0x6884205),(715,p 0x84205)] [])
theorem t4076_ok : checkTreeNode 11 72 6 [0,1,0,0,0,2,0,5,3,4] [] [] t4076 = true := by
  decide +kernel
def t4075 : CertTree := (.conflictDup 5 7 8 10)
theorem t4075_ok : checkTreeNode 11 72 6 [0,1,0,0,0,2,5,0,3,4] [] [] t4075 = true := by
  decide +kernel
def t4074 : CertTree := (.conflictDup 4 6 8 10)
theorem t4074_ok : checkTreeNode 11 72 6 [0,1,0,0,5,2,0,0,3,4] [] [] t4074 = true := by
  decide +kernel
def t4073 : CertTree := (.branch false t12839 [(0,t12840),(2,t12841),(4,t12842),(6,t12843),(7,t12844)])
theorem t4073_ok : checkTreeNode 11 72 6 [0,1,0,5,0,2,0,0,3,4] [] [] t4073 = true := by
  dsimp only [t4073, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t12839_ok,t12840_ok,t12841_ok,t12842_ok,t12843_ok,t12844_ok]
  decide +kernel
def t4072 : CertTree := (.dual 10003 [(116,p 0xaaa51cc54f1c830e410b),(117,p 0xaaa51cc54f18830c4109),(38,p 0xaa641cc3c91083084107),(2326,p 0xa9e39cc3491083084107),(930,p 0xf1ce60c5285)] [])
theorem t4072_ok : checkTreeNode 11 72 6 [0,1,5,0,0,2,0,0,3,4] [] [] t4072 = true := by
  decide +kernel
def t4071 : CertTree := (.advance 0 2 t12838)
theorem t4071_ok : checkTreeNode 11 72 6 [5,1,0,0,0,2,0,0,3,4] [] [] t4071 = true := by
  dsimp only [t4071, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t12838_ok]
  decide +kernel
def t4070 : CertTree := (.dual 30 [(1,p 0x1554a39889e68a310b),(2,p 0x1554839879a5883109),(2,p 0x153c73986963863107),(1,p 0x739c5884205),(9,p 0x3)] [])
theorem t4070_ok : checkTreeNode 11 72 6 [0,1,0,0,0,2,0,0,3,4] [5] [] t4070 = true := by
  decide +kernel
def t965 : CertTree := (.advance 1 3 t4078)
theorem t965_ok : checkTreeNode 11 72 5 [0,1,4,0,0,2,0,0,0,3] [] [] t965 = true := by
  dsimp only [t965, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t4078_ok]
  decide +kernel
def t963 : CertTree := (.dual 30 [(1,p 0x55554a39889e68a310b),(2,p 0x55554839879a5883109),(2,p 0x5553c73986963863107),(1,p 0x14948739c5884205),(9,p 0x3)] [])
theorem t963_ok : checkTreeNode 11 72 5 [0,1,0,0,0,2,0,0,0,3] [4] [] t963 = true := by
  decide +kernel
def t962 : CertTree := (.branch false t4070 [(0,t4071),(2,t4072),(3,t4073),(4,t4074),(6,t4075),(7,t4076)])
theorem t962_ok : checkTreeNode 11 72 5 [0,1,0,0,0,2,0,0,3,4] [] [] t962 = true := by
  dsimp only [t962, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t4070_ok,t4071_ok,t4072_ok,t4073_ok,t4074_ok,t4075_ok,t4076_ok]
  decide +kernel
end Pure11L72
