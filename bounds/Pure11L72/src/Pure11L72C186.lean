import Pure11L72C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000

namespace Pure11L72
open LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge
open LeapsInBounds.Golomb
def t227569 : CertTree := (.conflictDup 1 3 7 10)
theorem t227569_ok : checkTreeNode 11 72 16 [5,1,15,2,8,14,7,4,9,3] [] [] t227569 = true := by
  decide +kernel
def t227568 : CertTree := (.dual 30 [(1,p 0x34518828c2),(2,p 0x2c418820c2),(2,p 0x1c318818c2)] [])
theorem t227568_ok : checkTreeNode 11 72 16 [5,1,0,2,8,14,7,4,9,3] [15] [] t227568 = true := by
  decide +kernel
def t227567 : CertTree := (.conflictDup 2 4 7 10)
theorem t227567_ok : checkTreeNode 11 72 16 [5,1,15,2,7,11,8,4,10,3] [] [] t227567 = true := by
  decide +kernel
def t227566 : CertTree := (.dual 30 [(1,p 0x34518828c2),(2,p 0x2c418820c2),(2,p 0x1c318818c2)] [])
theorem t227566_ok : checkTreeNode 11 72 16 [5,1,0,2,7,11,8,4,10,3] [15] [] t227566 = true := by
  decide +kernel
def t224062 : CertTree := (.branch false t227568 [(2,t227569)])
theorem t224062_ok : checkTreeNode 11 72 15 [5,1,0,2,8,14,7,4,9,3] [] [] t224062 = true := by
  dsimp only [t224062, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t227568_ok,t227569_ok]
  decide +kernel
def t224061 : CertTree := (.conflictDup 2 4 7 10)
theorem t224061_ok : checkTreeNode 11 72 15 [5,1,14,2,8,0,7,4,9,3] [] [] t224061 = true := by
  decide +kernel
def t224060 : CertTree := (.dual 30 [(1,p 0x548314398834518828c2),(2,p 0x44731431882c418820c2),(2,p 0x1e318a1c318818c2),(1,p 0x318c)] [])
theorem t224060_ok : checkTreeNode 11 72 15 [5,1,0,2,8,0,7,4,9,3] [14] [] t224060 = true := by
  decide +kernel
def t224059 : CertTree := (.branch false t227566 [(2,t227567)])
theorem t224059_ok : checkTreeNode 11 72 15 [5,1,0,2,7,11,8,4,10,3] [] [] t224059 = true := by
  dsimp only [t224059, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t227566_ok,t227567_ok]
  decide +kernel
def t215766 : CertTree := (.conflictDup 4 6 6 10)
theorem t215766_ok : checkTreeNode 11 72 14 [5,1,0,2,13,9,8,4,7,3] [] [] t215766 = true := by
  decide +kernel
def t215765 : CertTree := (.conflictDup 1 3 7 10)
theorem t215765_ok : checkTreeNode 11 72 14 [5,1,13,2,0,9,8,4,7,3] [] [] t215765 = true := by
  decide +kernel
def t215764 : CertTree := (.dual 30 [(1,p 0x22394834518828c2),(2,p 0x1e31482c418820c2),(2,p 0x1a29481c318818c2),(1,p 0x294a)] [])
theorem t215764_ok : checkTreeNode 11 72 14 [5,1,0,2,0,9,8,4,7,3] [13] [] t215764 = true := by
  decide +kernel
def t215763 : CertTree := (.branch false t224060 [(2,t224061),(5,t224062)])
theorem t215763_ok : checkTreeNode 11 72 14 [5,1,0,2,8,0,7,4,9,3] [] [] t215763 = true := by
  dsimp only [t215763, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t224060_ok,t224061_ok,t224062_ok]
  decide +kernel
def t215762 : CertTree := (.conflictDup 3 6 6 9)
theorem t215762_ok : checkTreeNode 11 72 14 [5,1,0,2,7,13,10,4,8,3] [] [] t215762 = true := by
  decide +kernel
def t215761 : CertTree := (.conflictDup 2 4 7 10)
theorem t215761_ok : checkTreeNode 11 72 14 [5,1,13,2,7,0,10,4,8,3] [] [] t215761 = true := by
  decide +kernel
def t215760 : CertTree := (.dual 30 [(1,p 0x548314398834518828c2),(2,p 0x44731431882c418820c2),(2,p 0x1e318a1c318818c2),(1,p 0x318c)] [])
theorem t215760_ok : checkTreeNode 11 72 14 [5,1,0,2,7,0,10,4,8,3] [13] [] t215760 = true := by
  decide +kernel
def t215759 : CertTree := (.conflictDup 4 6 6 8)
theorem t215759_ok : checkTreeNode 11 72 14 [5,1,0,2,7,10,13,4,8,3] [] [] t215759 = true := by
  decide +kernel
def t215758 : CertTree := (.conflictDup 2 4 7 10)
theorem t215758_ok : checkTreeNode 11 72 14 [5,1,13,2,7,10,0,4,8,3] [] [] t215758 = true := by
  decide +kernel
def t215757 : CertTree := (.dual 30 [(1,p 0xa94730839439c834518828c2),(2,p 0x54839839ca2c418820c2),(2,p 0x1e39cc1c318818c2),(1,p 0x39ce)] [])
theorem t215757_ok : checkTreeNode 11 72 14 [5,1,0,2,7,10,0,4,8,3] [13] [] t215757 = true := by
  decide +kernel
def t215756 : CertTree := (.advance 7 9 t224059)
theorem t215756_ok : checkTreeNode 11 72 14 [5,1,0,2,7,11,8,4,10,3] [] [] t215756 = true := by
  dsimp only [t215756, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t224059_ok]
  decide +kernel
def t199069 : CertTree := (.branch false t215764 [(2,t215765),(4,t215766)])
theorem t199069_ok : checkTreeNode 11 72 13 [5,1,0,2,0,9,8,4,7,3] [] [] t199069 = true := by
  dsimp only [t199069, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t215764_ok,t215765_ok,t215766_ok]
  decide +kernel
def t199068 : CertTree := (.conflictDup 3 5 7 10)
theorem t199068_ok : checkTreeNode 11 72 13 [5,1,0,2,12,8,9,4,7,3] [] [] t199068 = true := by
  decide +kernel
def t199067 : CertTree := (.conflictDup 2 4 7 10)
theorem t199067_ok : checkTreeNode 11 72 13 [5,1,12,2,0,8,9,4,7,3] [] [] t199067 = true := by
  decide +kernel
def t199066 : CertTree := (.dual 30 [(1,p 0x22394834518828c2),(2,p 0x1e31482c418820c2),(2,p 0x1a29481c318818c2),(1,p 0x294a)] [])
theorem t199066_ok : checkTreeNode 11 72 13 [5,1,0,2,0,8,9,4,7,3] [12] [] t199066 = true := by
  decide +kernel
def t199065 : CertTree := (.advance 7 9 t215763)
theorem t199065_ok : checkTreeNode 11 72 13 [5,1,0,2,8,0,7,4,9,3] [] [] t199065 = true := by
  dsimp only [t199065, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t215763_ok]
  decide +kernel
def t199064 : CertTree := (.branch false t215760 [(2,t215761),(5,t215762)])
theorem t199064_ok : checkTreeNode 11 72 13 [5,1,0,2,7,0,10,4,8,3] [] [] t199064 = true := by
  dsimp only [t199064, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t215760_ok,t215761_ok,t215762_ok]
  decide +kernel
def t199063 : CertTree := (.branch false t215757 [(2,t215758),(6,t215759)])
theorem t199063_ok : checkTreeNode 11 72 13 [5,1,0,2,7,10,0,4,8,3] [] [] t199063 = true := by
  dsimp only [t199063, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t215757_ok,t215758_ok,t215759_ok]
  decide +kernel
def t199062 : CertTree := (.advance 8 10 t215756)
theorem t199062_ok : checkTreeNode 11 72 13 [5,1,0,2,7,11,8,4,10,3] [] [] t199062 = true := by
  dsimp only [t199062, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t215756_ok]
  decide +kernel
def t171743 : CertTree := (.dual 10002 [(1667,p 0x1a314824418820c2),(3333,p 0x294a)] [])
theorem t171743_ok : checkTreeNode 11 72 12 [6,1,0,2,0,10,11,4,5,3] [] [] t171743 = true := by
  decide +kernel
def t171742 : CertTree := (.dual 4 [(1,p 0x20e71220c4),(2,p 0x39ce)] [])
theorem t171742_ok : checkTreeNode 11 72 12 [6,1,0,2,11,10,0,4,5,3] [] [] t171742 = true := by
  decide +kernel
def t171741 : CertTree := (.conflictDup 1 3 7 10)
theorem t171741_ok : checkTreeNode 11 72 12 [6,1,11,2,0,10,0,4,5,3] [] [] t171741 = true := by
  decide +kernel
def t171740 : CertTree := (.dual 30 [(1,p 0x1528e622394834518828c2),(2,p 0x1520e61e31482c418820c2),(2,p 0xf1ce61a29481c318818c2),(1,p 0x739c294a)] [])
theorem t171740_ok : checkTreeNode 11 72 12 [6,1,0,2,0,10,0,4,5,3] [11] [] t171740 = true := by
  decide +kernel
def t171739 : CertTree := (.dual 4 [(1,p 0xd18a41220c4)] [])
theorem t171739_ok : checkTreeNode 11 72 12 [7,1,0,2,0,5,11,4,6,3] [] [] t171739 = true := by
  decide +kernel
def t171738 : CertTree := (.conflictDup 3 5 7 10)
theorem t171738_ok : checkTreeNode 11 72 12 [7,1,0,2,11,5,0,4,6,3] [] [] t171738 = true := by
  decide +kernel
def t171737 : CertTree := (.conflictDup 2 4 7 10)
theorem t171737_ok : checkTreeNode 11 72 12 [7,1,11,2,0,5,0,4,6,3] [] [] t171737 = true := by
  decide +kernel
def t171736 : CertTree := (.dual 30 [(1,p 0x1528e622394834518828c2),(2,p 0x1520e61e31482c418820c2),(2,p 0xf1ce61a29481c318818c2),(1,p 0x739c294a)] [])
theorem t171736_ok : checkTreeNode 11 72 12 [7,1,0,2,0,5,0,4,6,3] [11] [] t171736 = true := by
  decide +kernel
def t171735 : CertTree := (.advance 6 8 t199069)
theorem t171735_ok : checkTreeNode 11 72 12 [5,1,0,2,0,9,8,4,7,3] [] [] t171735 = true := by
  dsimp only [t171735, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t199069_ok]
  decide +kernel
def t171734 : CertTree := (.branch false t199066 [(2,t199067),(4,t199068)])
theorem t171734_ok : checkTreeNode 11 72 12 [5,1,0,2,0,8,9,4,7,3] [] [] t171734 = true := by
  dsimp only [t171734, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t199066_ok,t199067_ok,t199068_ok]
  decide +kernel
def t171733 : CertTree := (.advance 8 10 t199065)
theorem t171733_ok : checkTreeNode 11 72 12 [5,1,0,2,8,0,7,4,9,3] [] [] t171733 = true := by
  dsimp only [t171733, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t199065_ok]
  decide +kernel
def t171732 : CertTree := (.conflictDup 4 6 6 8)
theorem t171732_ok : checkTreeNode 11 72 12 [5,1,0,2,8,7,11,4,9,3] [] [] t171732 = true := by
  decide +kernel
def t171731 : CertTree := (.conflictDup 1 3 8 10)
theorem t171731_ok : checkTreeNode 11 72 12 [5,1,11,2,8,7,0,4,9,3] [] [] t171731 = true := by
  decide +kernel
def t171730 : CertTree := (.dual 30 [(1,p 0xa94730839439c834518828c2),(2,p 0x54839839ca2c418820c2),(2,p 0x1e39cc1c318818c2),(1,p 0x39ce)] [])
theorem t171730_ok : checkTreeNode 11 72 12 [5,1,0,2,8,7,0,4,9,3] [11] [] t171730 = true := by
  decide +kernel
def t171729 : CertTree := (.advance 7 9 t199064)
theorem t171729_ok : checkTreeNode 11 72 12 [5,1,0,2,7,0,10,4,8,3] [] [] t171729 = true := by
  dsimp only [t171729, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t199064_ok]
  decide +kernel
def t171728 : CertTree := (.advance 7 9 t199063)
theorem t171728_ok : checkTreeNode 11 72 12 [5,1,0,2,7,10,0,4,8,3] [] [] t171728 = true := by
  dsimp only [t171728, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t199063_ok]
  decide +kernel
def t171727 : CertTree := (.advance 6 8 t199062)
theorem t171727_ok : checkTreeNode 11 72 12 [5,1,0,2,7,11,8,4,10,3] [] [] t171727 = true := by
  dsimp only [t171727, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t199062_ok]
  decide +kernel
def t171726 : CertTree := (.conflictDup 2 4 8 10)
theorem t171726_ok : checkTreeNode 11 72 12 [5,1,11,2,7,0,8,4,10,3] [] [] t171726 = true := by
  decide +kernel
def t171725 : CertTree := (.dual 30 [(1,p 0x548314398834518828c2),(2,p 0x44731431882c418820c2),(2,p 0x1e318a1c318818c2),(1,p 0x318c)] [])
theorem t171725_ok : checkTreeNode 11 72 12 [5,1,0,2,7,0,8,4,10,3] [11] [] t171725 = true := by
  decide +kernel
def t171724 : CertTree := (.conflictDup 6 8 8 10)
theorem t171724_ok : checkTreeNode 11 72 12 [5,1,0,2,7,8,10,4,11,3] [] [] t171724 = true := by
  decide +kernel
def t171723 : CertTree := (.conflictDup 1 4 6 8)
theorem t171723_ok : checkTreeNode 11 72 12 [5,1,11,2,7,8,10,4,0,3] [] [] t171723 = true := by
  decide +kernel
def t171722 : CertTree := (.dual 30 [(1,p 0xa94940a49c524c34518828c2),(2,p 0x54a4a0524e2c418820c2),(2,p 0x2a52501c318818c2),(1,p 0x5252)] [])
theorem t171722_ok : checkTreeNode 11 72 12 [5,1,0,2,7,8,10,4,0,3] [11] [] t171722 = true := by
  decide +kernel
def t136318 : CertTree := (.dual 10002 [(1667,p 0x89a314824418820c2),(1666,p 0x1a294a)] [])
theorem t136318_ok : checkTreeNode 11 72 11 [6,1,0,2,0,0,10,4,5,3] [] [] t136318 = true := by
  decide +kernel
def t136317 : CertTree := (.branch false t171740 [(2,t171741),(4,t171742),(6,t171743)])
theorem t136317_ok : checkTreeNode 11 72 11 [6,1,0,2,0,10,0,4,5,3] [] [] t136317 = true := by
  dsimp only [t136317, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t171740_ok,t171741_ok,t171742_ok,t171743_ok]
  decide +kernel
def t136316 : CertTree := (.conflictDup 3 5 7 10)
theorem t136316_ok : checkTreeNode 11 72 11 [6,1,0,2,10,0,0,4,5,3] [] [] t136316 = true := by
  decide +kernel
def t136315 : CertTree := (.conflictDup 2 4 7 10)
theorem t136315_ok : checkTreeNode 11 72 11 [6,1,10,2,0,0,0,4,5,3] [] [] t136315 = true := by
  decide +kernel
def t136314 : CertTree := (.dual 30 [(1,p 0x2aaa2394834518828c2),(2,p 0x2a89e31482c418820c2),(2,p 0x1e79a29481c318818c2),(1,p 0x79a294a)] [])
theorem t136314_ok : checkTreeNode 11 72 11 [6,1,0,2,0,0,0,4,5,3] [10] [] t136314 = true := by
  decide +kernel
def t136313 : CertTree := (.branch false t171736 [(2,t171737),(4,t171738),(6,t171739)])
theorem t136313_ok : checkTreeNode 11 72 11 [7,1,0,2,0,5,0,4,6,3] [] [] t136313 = true := by
  dsimp only [t136313, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t171736_ok,t171737_ok,t171738_ok,t171739_ok]
  decide +kernel
def t136312 : CertTree := (.advance 7 9 t171735)
theorem t136312_ok : checkTreeNode 11 72 11 [5,1,0,2,0,9,8,4,7,3] [] [] t136312 = true := by
  dsimp only [t136312, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t171735_ok]
  decide +kernel
def t136311 : CertTree := (.advance 7 9 t171734)
theorem t136311_ok : checkTreeNode 11 72 11 [5,1,0,2,0,8,9,4,7,3] [] [] t136311 = true := by
  dsimp only [t136311, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t171734_ok]
  decide +kernel
def t136310 : CertTree := (.conflictDup 3 5 8 10)
theorem t136310_ok : checkTreeNode 11 72 11 [5,1,0,2,10,8,7,4,9,3] [] [] t136310 = true := by
  decide +kernel
def t136309 : CertTree := (.conflictDup 2 4 8 10)
theorem t136309_ok : checkTreeNode 11 72 11 [5,1,10,2,0,8,7,4,9,3] [] [] t136309 = true := by
  decide +kernel
def t136308 : CertTree := (.dual 30 [(1,p 0x22394834518828c2),(2,p 0x1e31482c418820c2),(2,p 0x1a29481c318818c2),(1,p 0x294a)] [])
theorem t136308_ok : checkTreeNode 11 72 11 [5,1,0,2,0,8,7,4,9,3] [10] [] t136308 = true := by
  decide +kernel
def t136307 : CertTree := (.advance 6 8 t171733)
theorem t136307_ok : checkTreeNode 11 72 11 [5,1,0,2,8,0,7,4,9,3] [] [] t136307 = true := by
  dsimp only [t136307, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t171733_ok]
  decide +kernel
def t136306 : CertTree := (.conflictDup 3 5 7 9)
theorem t136306_ok : checkTreeNode 11 72 11 [5,1,0,2,10,7,9,4,8,3] [] [] t136306 = true := by
  decide +kernel
def t136305 : CertTree := (.conflictDup 1 3 8 10)
theorem t136305_ok : checkTreeNode 11 72 11 [5,1,10,2,0,7,9,4,8,3] [] [] t136305 = true := by
  decide +kernel
def t136304 : CertTree := (.dual 30 [(1,p 0x22394834518828c2),(2,p 0x1e31482c418820c2),(2,p 0x1a29481c318818c2),(1,p 0x294a)] [])
theorem t136304_ok : checkTreeNode 11 72 11 [5,1,0,2,0,7,9,4,8,3] [10] [] t136304 = true := by
  decide +kernel
def t136303 : CertTree := (.branch false t171730 [(2,t171731),(6,t171732)])
theorem t136303_ok : checkTreeNode 11 72 11 [5,1,0,2,8,7,0,4,9,3] [] [] t136303 = true := by
  dsimp only [t136303, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t171730_ok,t171731_ok,t171732_ok]
  decide +kernel
def t136302 : CertTree := (.advance 8 10 t171729)
theorem t136302_ok : checkTreeNode 11 72 11 [5,1,0,2,7,0,10,4,8,3] [] [] t136302 = true := by
  dsimp only [t136302, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t171729_ok]
  decide +kernel
def t136301 : CertTree := (.advance 8 10 t171728)
theorem t136301_ok : checkTreeNode 11 72 11 [5,1,0,2,7,10,0,4,8,3] [] [] t136301 = true := by
  dsimp only [t136301, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t171728_ok]
  decide +kernel
def t136300 : CertTree := (.conflictDup 1 3 8 10)
theorem t136300_ok : checkTreeNode 11 72 11 [5,1,10,2,7,0,0,4,8,3] [] [] t136300 = true := by
  decide +kernel
def t136299 : CertTree := (.dual 30 [(1,p 0x15548314398834518828c2),(2,p 0x1544731431882c418820c2),(2,p 0x79e318a1c318818c2),(1,p 0x1e318c)] [])
theorem t136299_ok : checkTreeNode 11 72 11 [5,1,0,2,7,0,0,4,8,3] [10] [] t136299 = true := by
  decide +kernel
def t136298 : CertTree := (.branch false t171725 [(2,t171726),(5,t171727)])
theorem t136298_ok : checkTreeNode 11 72 11 [5,1,0,2,7,0,8,4,10,3] [] [] t136298 = true := by
  dsimp only [t136298, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t171725_ok,t171726_ok,t171727_ok]
  decide +kernel
def t136297 : CertTree := (.dual 9 [(1,p 0xa94940a49c524c2c518828c2)] [])
theorem t136297_ok : checkTreeNode 11 72 11 [5,1,0,2,7,10,8,4,0,3] [] [] t136297 = true := by
  decide +kernel
def t136296 : CertTree := (.conflictDup 2 4 6 8)
theorem t136296_ok : checkTreeNode 11 72 11 [5,1,10,2,7,0,8,4,0,3] [] [] t136296 = true := by
  decide +kernel
def t136295 : CertTree := (.dual 30 [(1,p 0x54a4a0524e548314398834518828c2),(2,p 0x54a4a0524e44731431882c418820c2),(2,p 0x1529281e318a1c318818c2),(1,p 0xa4a4318c)] [])
theorem t136295_ok : checkTreeNode 11 72 11 [5,1,0,2,7,0,8,4,0,3] [10] [] t136295 = true := by
  decide +kernel
def t136294 : CertTree := (.conflictDup 3 6 7 10)
theorem t136294_ok : checkTreeNode 11 72 11 [5,1,0,2,7,8,0,4,10,3] [] [] t136294 = true := by
  decide +kernel
def t136293 : CertTree := (.branch false t171722 [(2,t171723),(8,t171724)])
theorem t136293_ok : checkTreeNode 11 72 11 [5,1,0,2,7,8,10,4,0,3] [] [] t136293 = true := by
  dsimp only [t136293, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t171722_ok,t171723_ok,t171724_ok]
  decide +kernel
def t136292 : CertTree := (.dual 30 [(1,p 0x54a4a0a94730839439c8),(2,p 0x2a525054839839ca),(2,p 0x1529281e39cc),(1,p 0xa4a439ce)] [])
theorem t136292_ok : checkTreeNode 11 72 11 [5,1,10,2,7,8,0,4,0,3] [] [] t136292 = true := by
  decide +kernel
def t136291 : CertTree := (.dual 30 [(1,p 0x54a4a0a94730839439c834518828c2),(2,p 0x2a525054839839ca2c418820c2),(2,p 0x1529281e39cc1c318818c2),(1,p 0xa4a439ce)] [])
theorem t136291_ok : checkTreeNode 11 72 11 [5,1,0,2,7,8,0,4,0,3] [10] [] t136291 = true := by
  decide +kernel
def t97481 : CertTree := (.branch false t136314 [(2,t136315),(4,t136316),(5,t136317),(6,t136318)])
theorem t97481_ok : checkTreeNode 11 72 10 [6,1,0,2,0,0,0,4,5,3] [] [] t97481 = true := by
  dsimp only [t97481, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t136314_ok,t136315_ok,t136316_ok,t136317_ok,t136318_ok]
  decide +kernel
def t97480 : CertTree := (.advance 7 9 t136313)
theorem t97480_ok : checkTreeNode 11 72 10 [7,1,0,2,0,5,0,4,6,3] [] [] t97480 = true := by
  dsimp only [t97480, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t136313_ok]
  decide +kernel
def t97479 : CertTree := (.dual 13 [(1,p 0x2239482c418820c2),(1,p 0x1e314824418820c2)] [])
theorem t97479_ok : checkTreeNode 11 72 10 [6,1,0,2,0,5,9,4,8,3] [] [] t97479 = true := by
  decide +kernel
def t97478 : CertTree := (.conflictDup 3 5 8 10)
theorem t97478_ok : checkTreeNode 11 72 10 [6,1,0,2,9,5,0,4,8,3] [] [] t97478 = true := by
  decide +kernel
def t97477 : CertTree := (.conflictDup 2 4 8 10)
theorem t97477_ok : checkTreeNode 11 72 10 [6,1,9,2,0,5,0,4,8,3] [] [] t97477 = true := by
  decide +kernel
def t97476 : CertTree := (.dual 30 [(1,p 0x1528e622394834518828c2),(2,p 0x1520e61e31482c418820c2),(2,p 0xf1ce61a29481c318818c2),(1,p 0x739c294a)] [])
theorem t97476_ok : checkTreeNode 11 72 10 [6,1,0,2,0,5,0,4,8,3] [9] [] t97476 = true := by
  decide +kernel
def t97475 : CertTree := (.conflictDup 4 6 7 9)
theorem t97475_ok : checkTreeNode 11 72 10 [6,1,0,2,8,5,0,4,9,3] [] [] t97475 = true := by
  decide +kernel
def t97474 : CertTree := (.conflictDup 4 6 6 8)
theorem t97474_ok : checkTreeNode 11 72 10 [6,1,0,2,8,5,9,4,0,3] [] [] t97474 = true := by
  decide +kernel
def t97473 : CertTree := (.conflictDup 1 3 3 5)
theorem t97473_ok : checkTreeNode 11 72 10 [6,1,9,2,8,5,0,4,0,3] [] [] t97473 = true := by
  decide +kernel
def t97472 : CertTree := (.dual 30 [(1,p 0x54a4a0a94730839439c834518828c2),(2,p 0x2a525054839839ca2c418820c2),(2,p 0x1529281e39cc1c318818c2),(1,p 0xa4a439ce)] [])
theorem t97472_ok : checkTreeNode 11 72 10 [6,1,0,2,8,5,0,4,0,3] [9] [] t97472 = true := by
  decide +kernel
def t97471 : CertTree := (.advance 8 10 t136312)
theorem t97471_ok : checkTreeNode 11 72 10 [5,1,0,2,0,9,8,4,7,3] [] [] t97471 = true := by
  dsimp only [t97471, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t136312_ok]
  decide +kernel
def t97470 : CertTree := (.conflictDup 3 5 7 9)
theorem t97470_ok : checkTreeNode 11 72 10 [5,1,0,2,9,0,8,4,7,3] [] [] t97470 = true := by
  decide +kernel
def t97469 : CertTree := (.conflictDup 1 3 8 10)
theorem t97469_ok : checkTreeNode 11 72 10 [5,1,9,2,0,0,8,4,7,3] [] [] t97469 = true := by
  decide +kernel
def t97468 : CertTree := (.dual 30 [(1,p 0xaa2394834518828c2),(2,p 0x89e31482c418820c2),(2,p 0x79a29481c318818c2),(1,p 0x1a294a)] [])
theorem t97468_ok : checkTreeNode 11 72 10 [5,1,0,2,0,0,8,4,7,3] [9] [] t97468 = true := by
  decide +kernel
def t97467 : CertTree := (.advance 8 10 t136311)
theorem t97467_ok : checkTreeNode 11 72 10 [5,1,0,2,0,8,9,4,7,3] [] [] t97467 = true := by
  dsimp only [t97467, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t136311_ok]
  decide +kernel
def t97466 : CertTree := (.conflictDup 3 5 7 9)
theorem t97466_ok : checkTreeNode 11 72 10 [5,1,0,2,9,8,0,4,7,3] [] [] t97466 = true := by
  decide +kernel
def t97465 : CertTree := (.conflictDup 1 3 8 10)
theorem t97465_ok : checkTreeNode 11 72 10 [5,1,9,2,0,8,0,4,7,3] [] [] t97465 = true := by
  decide +kernel
def t97464 : CertTree := (.dual 30 [(1,p 0x1528e622394834518828c2),(2,p 0x1520e61e31482c418820c2),(2,p 0xf1ce61a29481c318818c2),(1,p 0x739c294a)] [])
theorem t97464_ok : checkTreeNode 11 72 10 [5,1,0,2,0,8,0,4,7,3] [9] [] t97464 = true := by
  decide +kernel
def t97463 : CertTree := (.branch false t136308 [(2,t136309),(4,t136310)])
theorem t97463_ok : checkTreeNode 11 72 10 [5,1,0,2,0,8,7,4,9,3] [] [] t97463 = true := by
  dsimp only [t97463, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t136308_ok,t136309_ok,t136310_ok]
  decide +kernel
def t97462 : CertTree := (.conflictDup 3 5 6 8)
theorem t97462_ok : checkTreeNode 11 72 10 [5,1,0,2,9,8,7,4,0,3] [] [] t97462 = true := by
  decide +kernel
def t97461 : CertTree := (.conflictDup 2 4 6 8)
theorem t97461_ok : checkTreeNode 11 72 10 [5,1,9,2,0,8,7,4,0,3] [] [] t97461 = true := by
  decide +kernel
def t97460 : CertTree := (.dual 30 [(1,p 0x54a4a0524e292622394834518828c2),(2,p 0x2a525029271e31482c418820c2),(2,p 0x1529281a29481c318818c2),(1,p 0xa4a4294a)] [])
theorem t97460_ok : checkTreeNode 11 72 10 [5,1,0,2,0,8,7,4,0,3] [9] [] t97460 = true := by
  decide +kernel
def t97459 : CertTree := (.advance 3 5 t136307)
theorem t97459_ok : checkTreeNode 11 72 10 [5,1,0,2,8,0,7,4,9,3] [] [] t97459 = true := by
  dsimp only [t97459, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t136307_ok]
  decide +kernel
def t97458 : CertTree := (.dual 10003 [(714,p 0xa94940a49c4a4c2c518820c2),(715,p 0xa94940a49c4a4c24418820c2)] [])
theorem t97458_ok : checkTreeNode 11 72 10 [5,1,0,2,8,9,7,4,0,3] [] [] t97458 = true := by
  decide +kernel
def t97457 : CertTree := (.conflictDup 2 4 6 8)
theorem t97457_ok : checkTreeNode 11 72 10 [5,1,9,2,8,0,7,4,0,3] [] [] t97457 = true := by
  decide +kernel
def t97456 : CertTree := (.dual 30 [(1,p 0x54a4a0524e548314398834518828c2),(2,p 0x54a4a0524e44731431882c418820c2),(2,p 0x1529281e318a1c318818c2),(1,p 0xa4a4318c)] [])
theorem t97456_ok : checkTreeNode 11 72 10 [5,1,0,2,8,0,7,4,0,3] [9] [] t97456 = true := by
  decide +kernel
def t97455 : CertTree := (.branch false t136304 [(2,t136305),(4,t136306)])
theorem t97455_ok : checkTreeNode 11 72 10 [5,1,0,2,0,7,9,4,8,3] [] [] t97455 = true := by
  dsimp only [t97455, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t136304_ok,t136305_ok,t136306_ok]
  decide +kernel
def t97454 : CertTree := (.conflictDup 3 5 8 10)
theorem t97454_ok : checkTreeNode 11 72 10 [5,1,0,2,9,7,0,4,8,3] [] [] t97454 = true := by
  decide +kernel
def t97453 : CertTree := (.conflictDup 2 4 8 10)
theorem t97453_ok : checkTreeNode 11 72 10 [5,1,9,2,0,7,0,4,8,3] [] [] t97453 = true := by
  decide +kernel
def t97452 : CertTree := (.dual 30 [(1,p 0x1528e622394834518828c2),(2,p 0x1520e61e31482c418820c2),(2,p 0xf1ce61a29481c318818c2),(1,p 0x739c294a)] [])
theorem t97452_ok : checkTreeNode 11 72 10 [5,1,0,2,0,7,0,4,8,3] [9] [] t97452 = true := by
  decide +kernel
def t97451 : CertTree := (.conflictDup 6 8 8 10)
theorem t97451_ok : checkTreeNode 11 72 10 [5,1,0,2,0,7,8,4,9,3] [] [] t97451 = true := by
  decide +kernel
def t97450 : CertTree := (.dual 10003 [(714,p 0xa94940a49c4a4c2c518820c2),(715,p 0xa94940a49c4a4c24418820c2)] [])
theorem t97450_ok : checkTreeNode 11 72 10 [5,1,0,2,9,7,8,4,0,3] [] [] t97450 = true := by
  decide +kernel
def t97449 : CertTree := (.conflictDup 1 4 6 8)
theorem t97449_ok : checkTreeNode 11 72 10 [5,1,9,2,0,7,8,4,0,3] [] [] t97449 = true := by
  decide +kernel
def t97448 : CertTree := (.dual 30 [(1,p 0x54a4a0524e292622394834518828c2),(2,p 0x2a525029271e31482c418820c2),(2,p 0x1529281a29481c318818c2),(1,p 0xa4a4294a)] [])
theorem t97448_ok : checkTreeNode 11 72 10 [5,1,0,2,0,7,8,4,0,3] [9] [] t97448 = true := by
  decide +kernel
def t97447 : CertTree := (.advance 3 5 t136303)
theorem t97447_ok : checkTreeNode 11 72 10 [5,1,0,2,8,7,0,4,9,3] [] [] t97447 = true := by
  dsimp only [t97447, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t136303_ok]
  decide +kernel
def t97446 : CertTree := (.dual 10001 [(417,p 0xa94940a49c524c34518828c2),(833,p 0xa94940a49c524c2c418820c2)] [])
theorem t97446_ok : checkTreeNode 11 72 10 [5,1,0,2,8,7,9,4,0,3] [] [] t97446 = true := by
  decide +kernel
def t97445 : CertTree := (.conflictDup 0 3 4 6)
theorem t97445_ok : checkTreeNode 11 72 10 [5,1,9,2,8,7,0,4,0,3] [] [] t97445 = true := by
  decide +kernel
def t97444 : CertTree := (.dual 30 [(1,p 0x54a4a0a94730839439c834518828c2),(2,p 0x2a525054839839ca2c418820c2),(2,p 0x1529281e39cc1c318818c2),(1,p 0xa4a439ce)] [])
theorem t97444_ok : checkTreeNode 11 72 10 [5,1,0,2,8,7,0,4,0,3] [9] [] t97444 = true := by
  decide +kernel
def t97443 : CertTree := (.branch false t136299 [(2,t136300),(5,t136301),(6,t136302)])
theorem t97443_ok : checkTreeNode 11 72 10 [5,1,0,2,7,0,0,4,8,3] [] [] t97443 = true := by
  dsimp only [t97443, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t136299_ok,t136300_ok,t136301_ok,t136302_ok]
  decide +kernel
def t97442 : CertTree := (.branch false t136295 [(2,t136296),(5,t136297),(8,t136298)])
theorem t97442_ok : checkTreeNode 11 72 10 [5,1,0,2,7,0,8,4,0,3] [] [] t97442 = true := by
  dsimp only [t97442, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t136295_ok,t136296_ok,t136297_ok,t136298_ok]
  decide +kernel
def t97441 : CertTree := (.branch false t136291 [(2,t136292),(6,t136293),(8,t136294)])
theorem t97441_ok : checkTreeNode 11 72 10 [5,1,0,2,7,8,0,4,0,3] [] [] t97441 = true := by
  dsimp only [t97441, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t136291_ok,t136292_ok,t136293_ok,t136294_ok]
  decide +kernel
def t59715 : CertTree := (.advance 7 9 t97481)
theorem t59715_ok : checkTreeNode 11 72 9 [6,1,0,2,0,0,0,4,5,3] [] [] t59715 = true := by
  dsimp only [t59715, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t97481_ok]
  decide +kernel
def t59714 : CertTree := (.dual 10002 [(1667,p 0x89a314824418820c2),(1666,p 0x6962948)] [])
theorem t59714_ok : checkTreeNode 11 72 9 [6,1,0,2,0,0,5,4,8,3] [] [] t59714 = true := by
  decide +kernel
def t59713 : CertTree := (.dual 50 [(3,p 0x54a4a0524e29262241482c518820c2),(2,p 0x54a4a0524e25261e31482c418820c2),(2,p 0x2a525029271a314824418820c2)] [])
theorem t59713_ok : checkTreeNode 11 72 9 [6,1,0,2,0,8,5,4,0,3] [] [] t59713 = true := by
  decide +kernel
def t59712 : CertTree := (.dual 10000 [(889,p 0x54a4a0524e4c831441882c518828c2),(222,p 0x54a4a0524e44631431882c518828c2),(2445,p 0x4a52)] [])
theorem t59712_ok : checkTreeNode 11 72 9 [6,1,0,2,8,0,5,4,0,3] [] [] t59712 = true := by
  decide +kernel
def t59711 : CertTree := (.conflictDup 1 3 6 8)
theorem t59711_ok : checkTreeNode 11 72 9 [6,1,8,2,0,0,5,4,0,3] [] [] t59711 = true := by
  decide +kernel
def t59710 : CertTree := (.dual 30 [(1,p 0xa94940a49caa2394834518828c2),(2,p 0xa94940a49c89e31482c418820c2),(2,p 0x54a4a079a29481c318818c2),(1,p 0x29291a294a)] [])
theorem t59710_ok : checkTreeNode 11 72 9 [6,1,0,2,0,0,5,4,0,3] [8] [] t59710 = true := by
  decide +kernel
def t59709 : CertTree := (.advance 8 10 t97480)
theorem t59709_ok : checkTreeNode 11 72 9 [7,1,0,2,0,5,0,4,6,3] [] [] t59709 = true := by
  dsimp only [t59709, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t97480_ok]
  decide +kernel
def t59708 : CertTree := (.branch false t97476 [(2,t97477),(4,t97478),(6,t97479)])
theorem t59708_ok : checkTreeNode 11 72 9 [6,1,0,2,0,5,0,4,8,3] [] [] t59708 = true := by
  dsimp only [t59708, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t97476_ok,t97477_ok,t97478_ok,t97479_ok]
  decide +kernel
def t59707 : CertTree := (.dual 50 [(3,p 0x54a4a0524e29262241482c518820c2),(2,p 0x54a4a0524e25261e31482c418820c2),(2,p 0x2a525029271a314824418820c2)] [])
theorem t59707_ok : checkTreeNode 11 72 9 [6,1,0,2,0,5,8,4,0,3] [] [] t59707 = true := by
  decide +kernel
def t59706 : CertTree := (.branch false t97472 [(2,t97473),(6,t97474),(8,t97475)])
theorem t59706_ok : checkTreeNode 11 72 9 [6,1,0,2,8,5,0,4,0,3] [] [] t59706 = true := by
  dsimp only [t59706, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t97472_ok,t97473_ok,t97474_ok,t97475_ok]
  decide +kernel
def t59705 : CertTree := (.dual 4 [(1,p 0x1529282241cc3452902946)] [])
theorem t59705_ok : checkTreeNode 11 72 9 [6,1,8,2,0,5,0,4,0,3] [] [] t59705 = true := by
  decide +kernel
def t59704 : CertTree := (.dual 30 [(1,p 0xa94941528e622394834518828c2),(2,p 0xa94941520e61e31482c418820c2),(2,p 0xa94940f1ce61a29481c318818c2),(1,p 0x14948739c294a)] [])
theorem t59704_ok : checkTreeNode 11 72 9 [6,1,0,2,0,5,0,4,0,3] [8] [] t59704 = true := by
  decide +kernel
def t59703 : CertTree := (.branch false t97468 [(2,t97469),(4,t97470),(5,t97471)])
theorem t59703_ok : checkTreeNode 11 72 9 [5,1,0,2,0,0,8,4,7,3] [] [] t59703 = true := by
  dsimp only [t59703, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t97468_ok,t97469_ok,t97470_ok,t97471_ok]
  decide +kernel
def t59702 : CertTree := (.branch false t97464 [(2,t97465),(4,t97466),(6,t97467)])
theorem t59702_ok : checkTreeNode 11 72 9 [5,1,0,2,0,8,0,4,7,3] [] [] t59702 = true := by
  dsimp only [t59702, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t97464_ok,t97465_ok,t97466_ok,t97467_ok]
  decide +kernel
def t59701 : CertTree := (.conflictDup 3 5 8 10)
theorem t59701_ok : checkTreeNode 11 72 9 [5,1,0,2,8,0,0,4,7,3] [] [] t59701 = true := by
  decide +kernel
def t59700 : CertTree := (.conflictDup 2 4 8 10)
theorem t59700_ok : checkTreeNode 11 72 9 [5,1,8,2,0,0,0,4,7,3] [] [] t59700 = true := by
  decide +kernel
def t59699 : CertTree := (.dual 30 [(1,p 0x2aaa2394834518828c2),(2,p 0x2a89e31482c418820c2),(2,p 0x1e79a29481c318818c2),(1,p 0x79a294a)] [])
theorem t59699_ok : checkTreeNode 11 72 9 [5,1,0,2,0,0,0,4,7,3] [8] [] t59699 = true := by
  decide +kernel
def t59698 : CertTree := (.conflictDup 6 8 8 10)
theorem t59698_ok : checkTreeNode 11 72 9 [5,1,0,2,0,0,7,4,8,3] [] [] t59698 = true := by
  decide +kernel
def t59697 : CertTree := (.branch false t97460 [(2,t97461),(4,t97462),(8,t97463)])
theorem t59697_ok : checkTreeNode 11 72 9 [5,1,0,2,0,8,7,4,0,3] [] [] t59697 = true := by
  dsimp only [t59697, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t97460_ok,t97461_ok,t97462_ok,t97463_ok]
  decide +kernel
def t59696 : CertTree := (.branch false t97456 [(2,t97457),(5,t97458),(8,t97459)])
theorem t59696_ok : checkTreeNode 11 72 9 [5,1,0,2,8,0,7,4,0,3] [] [] t59696 = true := by
  dsimp only [t59696, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t97456_ok,t97457_ok,t97458_ok,t97459_ok]
  decide +kernel
def t59695 : CertTree := (.conflictDup 1 4 6 8)
theorem t59695_ok : checkTreeNode 11 72 9 [5,1,8,2,0,0,7,4,0,3] [] [] t59695 = true := by
  decide +kernel
def t59694 : CertTree := (.dual 30 [(1,p 0xa94940a49caa2394834518828c2),(2,p 0xa94940a49c89e31482c418820c2),(2,p 0x54a4a079a29481c318818c2),(1,p 0x29291a294a)] [])
theorem t59694_ok : checkTreeNode 11 72 9 [5,1,0,2,0,0,7,4,0,3] [8] [] t59694 = true := by
  decide +kernel
def t59693 : CertTree := (.branch false t97452 [(2,t97453),(4,t97454),(6,t97455)])
theorem t59693_ok : checkTreeNode 11 72 9 [5,1,0,2,0,7,0,4,8,3] [] [] t59693 = true := by
  dsimp only [t59693, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t97452_ok,t97453_ok,t97454_ok,t97455_ok]
  decide +kernel
def t59692 : CertTree := (.branch false t97448 [(2,t97449),(4,t97450),(8,t97451)])
theorem t59692_ok : checkTreeNode 11 72 9 [5,1,0,2,0,7,8,4,0,3] [] [] t59692 = true := by
  dsimp only [t59692, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t97448_ok,t97449_ok,t97450_ok,t97451_ok]
  decide +kernel
def t59691 : CertTree := (.branch false t97444 [(2,t97445),(6,t97446),(8,t97447)])
theorem t59691_ok : checkTreeNode 11 72 9 [5,1,0,2,8,7,0,4,0,3] [] [] t59691 = true := by
  dsimp only [t59691, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t97444_ok,t97445_ok,t97446_ok,t97447_ok]
  decide +kernel
def t59690 : CertTree := (.dual 4 [(1,p 0x1529282241cc3452902946)] [])
theorem t59690_ok : checkTreeNode 11 72 9 [5,1,8,2,0,7,0,4,0,3] [] [] t59690 = true := by
  decide +kernel
def t59689 : CertTree := (.dual 30 [(1,p 0xa94941528e622394834518828c2),(2,p 0xa94941520e61e31482c418820c2),(2,p 0xa94940f1ce61a29481c318818c2),(1,p 0x14948739c294a)] [])
theorem t59689_ok : checkTreeNode 11 72 9 [5,1,0,2,0,7,0,4,0,3] [8] [] t59689 = true := by
  decide +kernel
def t59688 : CertTree := (.advance 3 5 t97443)
theorem t59688_ok : checkTreeNode 11 72 9 [5,1,0,2,7,0,0,4,8,3] [] [] t59688 = true := by
  dsimp only [t59688, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t97443_ok]
  decide +kernel
def t59687 : CertTree := (.advance 3 5 t97442)
theorem t59687_ok : checkTreeNode 11 72 9 [5,1,0,2,7,0,8,4,0,3] [] [] t59687 = true := by
  dsimp only [t59687, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t97442_ok]
  decide +kernel
def t59686 : CertTree := (.advance 3 5 t97441)
theorem t59686_ok : checkTreeNode 11 72 9 [5,1,0,2,7,8,0,4,0,3] [] [] t59686 = true := by
  dsimp only [t59686, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t97441_ok]
  decide +kernel
def t59685 : CertTree := (.conflictDup 1 3 3 5)
theorem t59685_ok : checkTreeNode 11 72 9 [5,1,8,2,7,0,0,4,0,3] [] [] t59685 = true := by
  decide +kernel
def t59684 : CertTree := (.dual 30 [(1,p 0xa949415548314398834518828c2),(2,p 0xa94941544731431882c418820c2),(2,p 0x54a4a079e318a1c318818c2),(1,p 0x29291e318c)] [])
theorem t59684_ok : checkTreeNode 11 72 9 [5,1,0,2,7,0,0,4,0,3] [8] [] t59684 = true := by
  decide +kernel
def t30384 : CertTree := (.dual 30 [(1,p 0x44729068a310b),(2,p 0x3c62905883109),(2,p 0x3452903863107),(1,p 0xa5285),(9,p 0x3)] [])
theorem t30384_ok : checkTreeNode 11 72 8 [0,1,0,2,0,6,7,4,5,3] [] [] t30384 = true := by
  decide +kernel
def t30383 : CertTree := (.conflictDup 3 5 7 9)
theorem t30383_ok : checkTreeNode 11 72 8 [0,1,0,2,7,6,0,4,5,3] [] [] t30383 = true := by
  decide +kernel
def t30382 : CertTree := (.conflictDup 1 3 8 10)
theorem t30382_ok : checkTreeNode 11 72 8 [0,1,7,2,0,6,0,4,5,3] [] [] t30382 = true := by
  decide +kernel
def t30381 : CertTree := (.conflictDup 0 2 8 10)
theorem t30381_ok : checkTreeNode 11 72 8 [7,1,0,2,0,6,0,4,5,3] [] [] t30381 = true := by
  decide +kernel
def t30380 : CertTree := (.dual 30 [(1,p 0x2a51cc44729068a310b),(2,p 0x2a41cc3c62905883109),(2,p 0x1e39cc3452903863107),(1,p 0x1ce70a5285),(9,p 0x3)] [])
theorem t30380_ok : checkTreeNode 11 72 8 [0,1,0,2,0,6,0,4,5,3] [7] [] t30380 = true := by
  decide +kernel
def t30379 : CertTree := (.advance 8 10 t59715)
theorem t30379_ok : checkTreeNode 11 72 8 [6,1,0,2,0,0,0,4,5,3] [] [] t30379 = true := by
  dsimp only [t30379, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t59715_ok]
  decide +kernel
def t30378 : CertTree := (.branch false t59710 [(2,t59711),(4,t59712),(5,t59713),(8,t59714)])
theorem t30378_ok : checkTreeNode 11 72 8 [6,1,0,2,0,0,5,4,0,3] [] [] t30378 = true := by
  dsimp only [t30378, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t59710_ok,t59711_ok,t59712_ok,t59713_ok,t59714_ok]
  decide +kernel
def t30377 : CertTree := (.dual 30 [(1,p 0x44729068a310b),(2,p 0x3c62905883109),(2,p 0x3452903863107),(1,p 0xa5285),(9,p 0x3)] [])
theorem t30377_ok : checkTreeNode 11 72 8 [0,1,0,2,0,5,7,4,6,3] [] [] t30377 = true := by
  decide +kernel
def t30376 : CertTree := (.conflictDup 3 5 8 10)
theorem t30376_ok : checkTreeNode 11 72 8 [0,1,0,2,7,5,0,4,6,3] [] [] t30376 = true := by
  decide +kernel
def t30375 : CertTree := (.conflictDup 2 4 8 10)
theorem t30375_ok : checkTreeNode 11 72 8 [0,1,7,2,0,5,0,4,6,3] [] [] t30375 = true := by
  decide +kernel
def t30374 : CertTree := (.advance 0 2 t59709)
theorem t30374_ok : checkTreeNode 11 72 8 [7,1,0,2,0,5,0,4,6,3] [] [] t30374 = true := by
  dsimp only [t30374, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t59709_ok]
  decide +kernel
def t30373 : CertTree := (.dual 30 [(1,p 0x2a51cc44729068a310b),(2,p 0x2a41cc3c62905883109),(2,p 0x1e39cc3452903863107),(1,p 0x1ce70a5285),(9,p 0x3)] [])
theorem t30373_ok : checkTreeNode 11 72 8 [0,1,0,2,0,5,0,4,6,3] [7] [] t30373 = true := by
  decide +kernel
def t30372 : CertTree := (.branch false t59704 [(2,t59705),(4,t59706),(6,t59707),(8,t59708)])
theorem t30372_ok : checkTreeNode 11 72 8 [6,1,0,2,0,5,0,4,0,3] [] [] t30372 = true := by
  dsimp only [t30372, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t59704_ok,t59705_ok,t59706_ok,t59707_ok,t59708_ok]
  decide +kernel
def t30371 : CertTree := (.branch false t59699 [(2,t59700),(4,t59701),(5,t59702),(6,t59703)])
theorem t30371_ok : checkTreeNode 11 72 8 [5,1,0,2,0,0,0,4,7,3] [] [] t30371 = true := by
  dsimp only [t30371, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t59699_ok,t59700_ok,t59701_ok,t59702_ok,t59703_ok]
  decide +kernel
def t30370 : CertTree := (.branch false t59694 [(2,t59695),(4,t59696),(5,t59697),(8,t59698)])
theorem t30370_ok : checkTreeNode 11 72 8 [5,1,0,2,0,0,7,4,0,3] [] [] t30370 = true := by
  dsimp only [t30370, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t59694_ok,t59695_ok,t59696_ok,t59697_ok,t59698_ok]
  decide +kernel
def t30369 : CertTree := (.branch false t59689 [(2,t59690),(4,t59691),(6,t59692),(8,t59693)])
theorem t30369_ok : checkTreeNode 11 72 8 [5,1,0,2,0,7,0,4,0,3] [] [] t30369 = true := by
  dsimp only [t30369, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t59689_ok,t59690_ok,t59691_ok,t59692_ok,t59693_ok]
  decide +kernel
def t30368 : CertTree := (.branch false t59684 [(2,t59685),(5,t59686),(6,t59687),(8,t59688)])
theorem t30368_ok : checkTreeNode 11 72 8 [5,1,0,2,7,0,0,4,0,3] [] [] t30368 = true := by
  dsimp only [t30368, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t59684_ok,t59685_ok,t59686_ok,t59687_ok,t59688_ok]
  decide +kernel
def t30367 : CertTree := (.dual 30 [(1,p 0xa9494155511ca40c51852882942),(2,p 0x2a52505513c62902946),(2,p 0x1529281e79a2948),(1,p 0xa4a479a294a)] [])
theorem t30367_ok : checkTreeNode 11 72 8 [5,1,7,2,0,0,0,4,0,3] [] [] t30367 = true := by
  decide +kernel
def t30366 : CertTree := (.dual 30 [(1,p 0x1529282aaa2394834518828c2),(2,p 0x1529282a89e31482c418820c2),(2,p 0x1529281e79a29481c318818c2),(1,p 0xa4a479a294a)] [])
theorem t30366_ok : checkTreeNode 11 72 8 [5,1,0,2,0,0,0,4,0,3] [7] [] t30366 = true := by
  decide +kernel
def t12555 : CertTree := (.dual 8 [(1,p 0x132c52904883105),(1,p 0xf2c52904883105),(2,p 0x1a58a5205)] [])
theorem t12555_ok : checkTreeNode 11 72 7 [0,1,0,2,0,0,6,4,5,3] [] [] t12555 = true := by
  decide +kernel
def t12554 : CertTree := (.branch false t30380 [(0,t30381),(2,t30382),(4,t30383),(6,t30384)])
theorem t12554_ok : checkTreeNode 11 72 7 [0,1,0,2,0,6,0,4,5,3] [] [] t12554 = true := by
  dsimp only [t12554, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t30380_ok,t30381_ok,t30382_ok,t30383_ok,t30384_ok]
  decide +kernel
def t12553 : CertTree := (.conflictDup 3 5 8 10)
theorem t12553_ok : checkTreeNode 11 72 7 [0,1,0,2,6,0,0,4,5,3] [] [] t12553 = true := by
  decide +kernel
def t12552 : CertTree := (.conflictDup 2 4 8 10)
theorem t12552_ok : checkTreeNode 11 72 7 [0,1,6,2,0,0,0,4,5,3] [] [] t12552 = true := by
  decide +kernel
def t12551 : CertTree := (.advance 0 2 t30379)
theorem t12551_ok : checkTreeNode 11 72 7 [6,1,0,2,0,0,0,4,5,3] [] [] t12551 = true := by
  dsimp only [t12551, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t30379_ok]
  decide +kernel
def t12550 : CertTree := (.dual 30 [(1,p 0x55544729068a310b),(2,p 0x5513c62905883109),(2,p 0x3cf3452903863107),(1,p 0x1e68a5285),(9,p 0x3)] [])
theorem t12550_ok : checkTreeNode 11 72 7 [0,1,0,2,0,0,0,4,5,3] [6] [] t12550 = true := by
  decide +kernel
def t12549 : CertTree := (.conflictDup 6 8 8 10)
theorem t12549_ok : checkTreeNode 11 72 7 [0,1,0,2,0,0,5,4,6,3] [] [] t12549 = true := by
  decide +kernel
def t12548 : CertTree := (.dual 10004 [(179,p 0xa94940a49c524c44729068a310b),(535,p 0xa94940a49c524c4472905883109),(179,p 0x54a4a0524e3c62905883109),(536,p 0x54a4a0524e3c62904883109)] [])
theorem t12548_ok : checkTreeNode 11 72 7 [0,1,0,2,0,6,5,4,0,3] [] [] t12548 = true := by
  decide +kernel
def t12547 : CertTree := (.dual 9999 [(667,p 0xa94940a49c98e628731058a3109),(666,p 0xa94940a49c88e62873105883109),(1334,p 0x129483),(3333,p 0x3)] [])
theorem t12547_ok : checkTreeNode 11 72 7 [0,1,0,2,6,0,5,4,0,3] [] [] t12547 = true := by
  decide +kernel
def t12546 : CertTree := (.conflictDup 1 4 6 8)
theorem t12546_ok : checkTreeNode 11 72 7 [0,1,6,2,0,0,5,4,0,3] [] [] t12546 = true := by
  decide +kernel
def t12545 : CertTree := (.advance 0 2 t30378)
theorem t12545_ok : checkTreeNode 11 72 7 [6,1,0,2,0,0,5,4,0,3] [] [] t12545 = true := by
  dsimp only [t12545, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t30378_ok]
  decide +kernel
def t12544 : CertTree := (.dual 30 [(1,p 0x15292814939544729068a310b),(2,p 0x1529281493913c62905883109),(2,p 0xa94940f3452903863107),(1,p 0xa4a468a5285),(9,p 0x3)] [])
theorem t12544_ok : checkTreeNode 11 72 7 [0,1,0,2,0,0,5,4,0,3] [6] [] t12544 = true := by
  decide +kernel
def t12543 : CertTree := (.branch false t30373 [(0,t30374),(2,t30375),(4,t30376),(6,t30377)])
theorem t12543_ok : checkTreeNode 11 72 7 [0,1,0,2,0,5,0,4,6,3] [] [] t12543 = true := by
  dsimp only [t12543, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t30373_ok,t30374_ok,t30375_ok,t30376_ok,t30377_ok]
  decide +kernel
def t12542 : CertTree := (.dual 10004 [(179,p 0xa94940a49c524c44729068a310b),(535,p 0xa94940a49c524c4472905883109),(179,p 0x54a4a0524e3c62905883109),(536,p 0x54a4a0524e3c62904883109)] [])
theorem t12542_ok : checkTreeNode 11 72 7 [0,1,0,2,0,5,6,4,0,3] [] [] t12542 = true := by
  decide +kernel
def t12541 : CertTree := (.dual 10002 [(370,p 0xa94941524e610728839068c310d),(618,p 0xa94941520e60e728739058a310b),(308,p 0x1525280e7385),(679,p 0x29290e7385),(62,p 0x149485),(1296,p 0x129485)] [])
theorem t12541_ok : checkTreeNode 11 72 7 [0,1,0,2,6,5,0,4,0,3] [] [] t12541 = true := by
  decide +kernel
def t12540 : CertTree := (.dual 30 [(1,p 0xa94941528e622394818a30a510b),(2,p 0x54a4a0a90730f18a40a5189),(2,p 0x2a52503c739868a5207),(1,p 0x52521ce70a5285),(9,p 0x3)] [])
theorem t12540_ok : checkTreeNode 11 72 7 [0,1,6,2,0,5,0,4,0,3] [] [] t12540 = true := by
  decide +kernel
def t12539 : CertTree := (.advance 0 2 t30372)
theorem t12539_ok : checkTreeNode 11 72 7 [6,1,0,2,0,5,0,4,0,3] [] [] t12539 = true := by
  dsimp only [t12539, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t30372_ok]
  decide +kernel
def t12538 : CertTree := (.dual 30 [(1,p 0x1529282a51cc44729068a310b),(2,p 0x1529282a41cc3c62905883109),(2,p 0x1529281e39cc3452903863107),(1,p 0x52521ce70a5285),(9,p 0x3)] [])
theorem t12538_ok : checkTreeNode 11 72 7 [0,1,0,2,0,5,0,4,0,3] [6] [] t12538 = true := by
  decide +kernel
def t12537 : CertTree := (.dual 9999 [(234,p 0x2aa90628731068a310b),(547,p 0x2a88e628631058a3109),(547,p 0x2268c62863105883107),(2500,p 0x78c6305)] [])
theorem t12537_ok : checkTreeNode 11 72 7 [0,1,0,2,5,0,0,4,6,3] [] [] t12537 = true := by
  decide +kernel
def t12536 : CertTree := (.dual 10001 [(263,p 0xa94940a49ca90628731068a310b),(1053,p 0xa94940a49c88e62863105883109),(789,p 0x29290c6305),(2895,p 0x3)] [])
theorem t12536_ok : checkTreeNode 11 72 7 [0,1,0,2,5,0,6,4,0,3] [] [] t12536 = true := by
  decide +kernel
def t12535 : CertTree := (.dual 10002 [(370,p 0xa94941524e610728839068c310d),(618,p 0xa94941520e60e728739058a310b),(308,p 0x1525280e7385),(679,p 0x29290e7385),(62,p 0x149485),(1296,p 0x129485)] [])
theorem t12535_ok : checkTreeNode 11 72 7 [0,1,0,2,5,6,0,4,0,3] [] [] t12535 = true := by
  decide +kernel
def t12534 : CertTree := (.conflictDup 1 3 3 5)
theorem t12534_ok : checkTreeNode 11 72 7 [0,1,6,2,5,0,0,4,0,3] [] [] t12534 = true := by
  decide +kernel
def t12533 : CertTree := (.conflictDup 0 2 3 5)
theorem t12533_ok : checkTreeNode 11 72 7 [6,1,0,2,5,0,0,4,0,3] [] [] t12533 = true := by
  decide +kernel
def t12532 : CertTree := (.dual 30 [(1,p 0x1529282aa90628731068a310b),(2,p 0x1529282a88e62863105883109),(2,p 0xa94940f3c63143863107),(1,p 0xa4a478c6305),(9,p 0x3)] [])
theorem t12532_ok : checkTreeNode 11 72 7 [0,1,0,2,5,0,0,4,0,3] [6] [] t12532 = true := by
  decide +kernel
def t12531 : CertTree := (.branch false t30366 [(2,t30367),(4,t30368),(5,t30369),(6,t30370),(8,t30371)])
theorem t12531_ok : checkTreeNode 11 72 7 [5,1,0,2,0,0,0,4,0,3] [] [] t12531 = true := by
  dsimp only [t12531, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t30366_ok,t30367_ok,t30368_ok,t30369_ok,t30370_ok,t30371_ok]
  decide +kernel
def t3939 : CertTree := (.branch false t12550 [(0,t12551),(2,t12552),(4,t12553),(5,t12554),(6,t12555)])
theorem t3939_ok : checkTreeNode 11 72 6 [0,1,0,2,0,0,0,4,5,3] [] [] t3939 = true := by
  dsimp only [t3939, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t12550_ok,t12551_ok,t12552_ok,t12553_ok,t12554_ok,t12555_ok]
  decide +kernel
def t3938 : CertTree := (.branch false t12544 [(0,t12545),(2,t12546),(4,t12547),(5,t12548),(8,t12549)])
theorem t3938_ok : checkTreeNode 11 72 6 [0,1,0,2,0,0,5,4,0,3] [] [] t3938 = true := by
  dsimp only [t3938, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t12544_ok,t12545_ok,t12546_ok,t12547_ok,t12548_ok,t12549_ok]
  decide +kernel
def t3937 : CertTree := (.branch false t12538 [(0,t12539),(2,t12540),(4,t12541),(6,t12542),(8,t12543)])
theorem t3937_ok : checkTreeNode 11 72 6 [0,1,0,2,0,5,0,4,0,3] [] [] t3937 = true := by
  dsimp only [t3937, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t12538_ok,t12539_ok,t12540_ok,t12541_ok,t12542_ok,t12543_ok]
  decide +kernel
def t3936 : CertTree := (.branch false t12532 [(0,t12533),(2,t12534),(5,t12535),(6,t12536),(8,t12537)])
theorem t3936_ok : checkTreeNode 11 72 6 [0,1,0,2,5,0,0,4,0,3] [] [] t3936 = true := by
  dsimp only [t3936, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t12532_ok,t12533_ok,t12534_ok,t12535_ok,t12536_ok,t12537_ok]
  decide +kernel
def t3935 : CertTree := (.dual 30 [(1,p 0x1529282aaa2394818a30a510b),(2,p 0xa94941544f18a40a5189),(2,p 0x54a4a079e68a5207),(1,p 0x29291e68a5285),(9,p 0x3)] [])
theorem t3935_ok : checkTreeNode 11 72 6 [0,1,5,2,0,0,0,4,0,3] [] [] t3935 = true := by
  decide +kernel
def t3934 : CertTree := (.advance 0 2 t12531)
theorem t3934_ok : checkTreeNode 11 72 6 [5,1,0,2,0,0,0,4,0,3] [] [] t3934 = true := by
  dsimp only [t3934, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t12531_ok]
  decide +kernel
def t3933 : CertTree := (.dual 30 [(1,p 0x2a525055544729068a310b),(2,p 0x2a52505513c62905883109),(2,p 0x2a52503cf3452903863107),(1,p 0x29291e68a5285),(9,p 0x3)] [])
theorem t3933_ok : checkTreeNode 11 72 6 [0,1,0,2,0,0,0,4,0,3] [5] [] t3933 = true := by
  decide +kernel
def t895 : CertTree := (.branch false t3933 [(0,t3934),(2,t3935),(4,t3936),(5,t3937),(6,t3938),(8,t3939)])
theorem t895_ok : checkTreeNode 11 72 5 [0,1,0,2,0,0,0,4,0,3] [] [] t895 = true := by
  dsimp only [t895, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t3933_ok,t3934_ok,t3935_ok,t3936_ok,t3937_ok,t3938_ok,t3939_ok]
  decide +kernel
end Pure11L72
