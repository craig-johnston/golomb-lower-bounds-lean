import Pure11L72C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000

namespace Pure11L72
open LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge
open LeapsInBounds.Golomb
def t230164 : CertTree := (.conflictDup 1 4 6 10)
theorem t230164_ok : checkTreeNode 11 72 18 [5,1,17,7,2,14,10,3,8,4] [] [] t230164 = true := by
  decide +kernel
def t230163 : CertTree := (.dual 30 [(1,p 0x34518828c2),(2,p 0x2c418820c2),(2,p 0x1c318818c2)] [])
theorem t230163_ok : checkTreeNode 11 72 18 [5,1,0,7,2,14,10,3,8,4] [17] [] t230163 = true := by
  decide +kernel
def t229449 : CertTree := (.branch false t230163 [(2,t230164)])
theorem t229449_ok : checkTreeNode 11 72 17 [5,1,0,7,2,14,10,3,8,4] [] [] t229449 = true := by
  dsimp only [t229449, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t230163_ok,t230164_ok]
  decide +kernel
def t227581 : CertTree := (.advance 4 6 t229449)
theorem t227581_ok : checkTreeNode 11 72 16 [5,1,0,7,2,14,10,3,8,4] [] [] t227581 = true := by
  dsimp only [t227581, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t229449_ok]
  decide +kernel
def t227580 : CertTree := (.conflictDup 2 5 6 9)
theorem t227580_ok : checkTreeNode 11 72 16 [4,1,15,7,2,10,13,3,8,6] [] [] t227580 = true := by
  decide +kernel
def t227579 : CertTree := (.dual 30 [(1,p 0x34518828c2),(2,p 0x2c418820c2),(2,p 0x1c318818c2)] [])
theorem t227579_ok : checkTreeNode 11 72 16 [4,1,0,7,2,10,13,3,8,6] [15] [] t227579 = true := by
  decide +kernel
def t224172 : CertTree := (.conflictDup 3 6 7 10)
theorem t224172_ok : checkTreeNode 11 72 15 [6,1,9,11,13,2,3,14,8,4] [] [] t224172 = true := by
  decide +kernel
def t224171 : CertTree := (.dual 30 [(1,p 0xa94838a418420a),(2,p 0x54a41c420c),(2,p 0x5210)] [])
theorem t224171_ok : checkTreeNode 11 72 15 [6,1,9,11,13,2,3,0,8,4] [14] [] t224171 = true := by
  decide +kernel
def t224105 : CertTree := (.advance 7 10 t227581)
theorem t224105_ok : checkTreeNode 11 72 15 [5,1,0,7,2,14,10,3,8,4] [] [] t224105 = true := by
  dsimp only [t224105, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t227581_ok]
  decide +kernel
def t224104 : CertTree := (.conflictDup 1 3 7 10)
theorem t224104_ok : checkTreeNode 11 72 15 [5,1,14,7,2,0,10,3,8,4] [] [] t224104 = true := by
  decide +kernel
def t224103 : CertTree := (.dual 30 [(1,p 0x548314398834518828c2),(2,p 0x44731431882c418820c2),(2,p 0x1e318a1c318818c2),(1,p 0x318c)] [])
theorem t224103_ok : checkTreeNode 11 72 15 [5,1,0,7,2,0,10,3,8,4] [14] [] t224103 = true := by
  decide +kernel
def t224102 : CertTree := (.branch false t227579 [(2,t227580)])
theorem t224102_ok : checkTreeNode 11 72 15 [4,1,0,7,2,10,13,3,8,6] [] [] t224102 = true := by
  dsimp only [t224102, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t227579_ok,t227580_ok]
  decide +kernel
def t216091 : CertTree := (.conflictDup 1 4 7 9)
theorem t216091_ok : checkTreeNode 11 72 14 [6,1,9,11,0,2,3,13,8,4] [] [] t216091 = true := by
  decide +kernel
def t216090 : CertTree := (.branch false t224171 [(7,t224172)])
theorem t216090_ok : checkTreeNode 11 72 14 [6,1,9,11,13,2,3,0,8,4] [] [] t216090 = true := by
  dsimp only [t216090, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t224171_ok,t224172_ok]
  decide +kernel
def t216089 : CertTree := (.dual 30 [(1,p 0x1529071483111ca40c51852882942),(2,p 0x54a41c420c3c62902946),(2,p 0x29081a2948),(1,p 0x294a)] [])
theorem t216089_ok : checkTreeNode 11 72 14 [6,1,9,11,0,2,3,0,8,4] [13] [] t216089 = true := by
  decide +kernel
def t215867 : CertTree := (.branch false t224103 [(2,t224104),(5,t224105)])
theorem t215867_ok : checkTreeNode 11 72 14 [5,1,0,7,2,0,10,3,8,4] [] [] t215867 = true := by
  dsimp only [t215867, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t224103_ok,t224104_ok,t224105_ok]
  decide +kernel
def t215866 : CertTree := (.dual 11 [(1,p 0x34618828c2)] [])
theorem t215866_ok : checkTreeNode 11 72 14 [4,1,0,10,2,7,13,3,8,6] [] [] t215866 = true := by
  decide +kernel
def t215865 : CertTree := (.conflictDup 1 3 8 10)
theorem t215865_ok : checkTreeNode 11 72 14 [4,1,13,10,2,7,0,3,8,6] [] [] t215865 = true := by
  decide +kernel
def t215864 : CertTree := (.dual 30 [(1,p 0xa94730839439c834518828c2),(2,p 0x54839839ca2c418820c2),(2,p 0x1e39cc1c318818c2),(1,p 0x39ce)] [])
theorem t215864_ok : checkTreeNode 11 72 14 [4,1,0,10,2,7,0,3,8,6] [13] [] t215864 = true := by
  decide +kernel
def t215863 : CertTree := (.advance 8 10 t224102)
theorem t215863_ok : checkTreeNode 11 72 14 [4,1,0,7,2,10,13,3,8,6] [] [] t215863 = true := by
  dsimp only [t215863, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t224102_ok]
  decide +kernel
def t215862 : CertTree := (.conflictDup 1 3 8 10)
theorem t215862_ok : checkTreeNode 11 72 14 [4,1,13,7,2,10,0,3,8,6] [] [] t215862 = true := by
  decide +kernel
def t215861 : CertTree := (.dual 30 [(1,p 0xa94730839439c834518828c2),(2,p 0x54839839ca2c418820c2),(2,p 0x1e39cc1c318818c2),(1,p 0x39ce)] [])
theorem t215861_ok : checkTreeNode 11 72 14 [4,1,0,7,2,10,0,3,8,6] [13] [] t215861 = true := by
  decide +kernel
def t199575 : CertTree := (.branch false t216089 [(4,t216090),(7,t216091)])
theorem t199575_ok : checkTreeNode 11 72 13 [6,1,9,11,0,2,3,0,8,4] [] [] t199575 = true := by
  dsimp only [t199575, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t216089_ok,t216090_ok,t216091_ok]
  decide +kernel
def t199222 : CertTree := (.advance 6 8 t215867)
theorem t199222_ok : checkTreeNode 11 72 13 [5,1,0,7,2,0,10,3,8,4] [] [] t199222 = true := by
  dsimp only [t199222, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t215867_ok]
  decide +kernel
def t199221 : CertTree := (.branch false t215864 [(2,t215865),(6,t215866)])
theorem t199221_ok : checkTreeNode 11 72 13 [4,1,0,10,2,7,0,3,8,6] [] [] t199221 = true := by
  dsimp only [t199221, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t215864_ok,t215865_ok,t215866_ok]
  decide +kernel
def t199220 : CertTree := (.conflictDup 4 6 8 10)
theorem t199220_ok : checkTreeNode 11 72 13 [4,1,0,7,2,12,10,3,8,6] [] [] t199220 = true := by
  decide +kernel
def t199219 : CertTree := (.conflictDup 0 3 7 10)
theorem t199219_ok : checkTreeNode 11 72 13 [4,1,12,7,2,0,10,3,8,6] [] [] t199219 = true := by
  decide +kernel
def t199218 : CertTree := (.dual 30 [(1,p 0x548314398834518828c2),(2,p 0x44731431882c418820c2),(2,p 0x1e318a1c318818c2),(1,p 0x318c)] [])
theorem t199218_ok : checkTreeNode 11 72 13 [4,1,0,7,2,0,10,3,8,6] [12] [] t199218 = true := by
  decide +kernel
def t199217 : CertTree := (.branch false t215861 [(2,t215862),(6,t215863)])
theorem t199217_ok : checkTreeNode 11 72 13 [4,1,0,7,2,10,0,3,8,6] [] [] t199217 = true := by
  dsimp only [t199217, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t215861_ok,t215862_ok,t215863_ok]
  decide +kernel
def t172338 : CertTree := (.conflictDup 0 3 5 8)
theorem t172338_ok : checkTreeNode 11 72 12 [6,1,9,0,0,2,3,11,8,4] [] [] t172338 = true := by
  decide +kernel
def t172337 : CertTree := (.conflictDup 0 3 4 7)
theorem t172337_ok : checkTreeNode 11 72 12 [6,1,9,0,11,2,3,0,8,4] [] [] t172337 = true := by
  decide +kernel
def t172336 : CertTree := (.advance 8 10 t199575)
theorem t172336_ok : checkTreeNode 11 72 12 [6,1,9,11,0,2,3,0,8,4] [] [] t172336 = true := by
  dsimp only [t172336, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t199575_ok]
  decide +kernel
def t172335 : CertTree := (.dual 30 [(1,p 0x2a520e29062278c41852082902),(2,p 0x2a520e21061e68a41842082102),(2,p 0x29081a2908),(1,p 0x162108)] [])
theorem t172335_ok : checkTreeNode 11 72 12 [6,1,9,0,0,2,3,0,8,4] [11] [] t172335 = true := by
  decide +kernel
def t171955 : CertTree := (.advance 8 10 t199222)
theorem t171955_ok : checkTreeNode 11 72 12 [5,1,0,7,2,0,10,3,8,4] [] [] t171955 = true := by
  dsimp only [t171955, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t199222_ok]
  decide +kernel
def t171954 : CertTree := (.advance 3 5 t199221)
theorem t171954_ok : checkTreeNode 11 72 12 [4,1,0,10,2,7,0,3,8,6] [] [] t171954 = true := by
  dsimp only [t171954, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t199221_ok]
  decide +kernel
def t171953 : CertTree := (.branch false t199218 [(2,t199219),(5,t199220)])
theorem t171953_ok : checkTreeNode 11 72 12 [4,1,0,7,2,0,10,3,8,6] [] [] t171953 = true := by
  dsimp only [t171953, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t199218_ok,t199219_ok,t199220_ok]
  decide +kernel
def t171952 : CertTree := (.advance 4 6 t199217)
theorem t171952_ok : checkTreeNode 11 72 12 [4,1,0,7,2,10,0,3,8,6] [] [] t171952 = true := by
  dsimp only [t171952, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t199217_ok]
  decide +kernel
def t137222 : CertTree := (.branch false t172335 [(3,t172336),(4,t172337),(7,t172338)])
theorem t137222_ok : checkTreeNode 11 72 11 [6,1,9,0,0,2,3,0,8,4] [] [] t137222 = true := by
  dsimp only [t137222, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t172335_ok,t172336_ok,t172337_ok,t172338_ok]
  decide +kernel
def t136678 : CertTree := (.dual 30 [(1,p 0xf34518828c2),(2,p 0xd2c418820c2),(2,p 0xb1c318818c2),(1,p 0x2108)] [])
theorem t136678_ok : checkTreeNode 11 72 11 [5,1,0,0,2,7,10,3,8,4] [] [] t136678 = true := by
  decide +kernel
def t136677 : CertTree := (.conflictDup 3 5 8 10)
theorem t136677_ok : checkTreeNode 11 72 11 [5,1,0,10,2,7,0,3,8,4] [] [] t136677 = true := by
  decide +kernel
def t136676 : CertTree := (.conflictDup 1 3 7 9)
theorem t136676_ok : checkTreeNode 11 72 11 [5,1,10,0,2,7,0,3,8,4] [] [] t136676 = true := by
  decide +kernel
def t136675 : CertTree := (.dual 30 [(1,p 0x1528e610728f34518828c2),(2,p 0x1520e60e728d2c418820c2),(2,p 0x78e730b1c318818c2),(1,p 0x739c2108)] [])
theorem t136675_ok : checkTreeNode 11 72 11 [5,1,0,0,2,7,0,3,8,4] [10] [] t136675 = true := by
  decide +kernel
def t136674 : CertTree := (.advance 7 9 t171955)
theorem t136674_ok : checkTreeNode 11 72 11 [5,1,0,7,2,0,10,3,8,4] [] [] t136674 = true := by
  dsimp only [t136674, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t171955_ok]
  decide +kernel
def t136673 : CertTree := (.conflictDup 4 6 8 10)
theorem t136673_ok : checkTreeNode 11 72 11 [5,1,0,7,2,10,0,3,8,4] [] [] t136673 = true := by
  decide +kernel
def t136672 : CertTree := (.conflictDup 1 3 7 9)
theorem t136672_ok : checkTreeNode 11 72 11 [5,1,10,7,2,0,0,3,8,4] [] [] t136672 = true := by
  decide +kernel
def t136671 : CertTree := (.dual 30 [(1,p 0x15548314398834518828c2),(2,p 0x1544731431882c418820c2),(2,p 0x79e318a1c318818c2),(1,p 0x1e318c)] [])
theorem t136671_ok : checkTreeNode 11 72 11 [5,1,0,7,2,0,0,3,8,4] [10] [] t136671 = true := by
  decide +kernel
def t136670 : CertTree := (.conflictDup 0 3 7 9)
theorem t136670_ok : checkTreeNode 11 72 11 [5,1,7,0,2,0,9,3,10,4] [] [] t136670 = true := by
  decide +kernel
def t136669 : CertTree := (.conflictDup 4 6 6 8)
theorem t136669_ok : checkTreeNode 11 72 11 [5,1,7,0,2,10,9,3,0,4] [] [] t136669 = true := by
  decide +kernel
def t136668 : CertTree := (.conflictDup 3 5 6 8)
theorem t136668_ok : checkTreeNode 11 72 11 [5,1,7,10,2,0,9,3,0,4] [] [] t136668 = true := by
  decide +kernel
def t136667 : CertTree := (.dual 30 [(1,p 0x54a4a0524e54831478c41852082902),(2,p 0x54a4a0524e44731468a41842082102),(2,p 0x2a52503c63142908),(1,p 0x1494863182108)] [])
theorem t136667_ok : checkTreeNode 11 72 11 [5,1,7,0,2,0,9,3,0,4] [10] [] t136667 = true := by
  decide +kernel
def t136666 : CertTree := (.conflictDup 0 3 7 9)
theorem t136666_ok : checkTreeNode 11 72 11 [5,1,7,0,2,9,0,3,10,4] [] [] t136666 = true := by
  decide +kernel
def t136665 : CertTree := (.conflictDup 0 3 6 8)
theorem t136665_ok : checkTreeNode 11 72 11 [5,1,7,0,2,9,10,3,0,4] [] [] t136665 = true := by
  decide +kernel
def t136664 : CertTree := (.dual 30 [(1,p 0x54a4a0a94730839439c8),(2,p 0x2a525054839839ca),(2,p 0x1529281e39cc),(1,p 0xa4a439ce)] [])
theorem t136664_ok : checkTreeNode 11 72 11 [5,1,7,10,2,9,0,3,0,4] [] [] t136664 = true := by
  decide +kernel
def t136663 : CertTree := (.dual 30 [(1,p 0x54a4a0a94730839478c41852082902),(2,p 0x54a4a0a90730739468a41842082102),(2,p 0x2a52503c73982908),(1,p 0x14948739c2108)] [])
theorem t136663_ok : checkTreeNode 11 72 11 [5,1,7,0,2,9,0,3,0,4] [10] [] t136663 = true := by
  decide +kernel
def t136662 : CertTree := (.conflictDup 5 7 7 10)
theorem t136662_ok : checkTreeNode 11 72 11 [4,1,0,0,2,7,10,3,8,6] [] [] t136662 = true := by
  decide +kernel
def t136661 : CertTree := (.advance 7 9 t171954)
theorem t136661_ok : checkTreeNode 11 72 11 [4,1,0,10,2,7,0,3,8,6] [] [] t136661 = true := by
  dsimp only [t136661, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t171954_ok]
  decide +kernel
def t136660 : CertTree := (.conflictDup 1 3 7 9)
theorem t136660_ok : checkTreeNode 11 72 11 [4,1,10,0,2,7,0,3,8,6] [] [] t136660 = true := by
  decide +kernel
def t136659 : CertTree := (.dual 30 [(1,p 0x1528e610728f34518828c2),(2,p 0x1520e60e728d2c418820c2),(2,p 0x78e730b1c318818c2),(1,p 0x739c2108)] [])
theorem t136659_ok : checkTreeNode 11 72 11 [4,1,0,0,2,7,0,3,8,6] [10] [] t136659 = true := by
  decide +kernel
def t136658 : CertTree := (.advance 7 9 t171953)
theorem t136658_ok : checkTreeNode 11 72 11 [4,1,0,7,2,0,10,3,8,6] [] [] t136658 = true := by
  dsimp only [t136658, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t171953_ok]
  decide +kernel
def t136657 : CertTree := (.advance 7 9 t171952)
theorem t136657_ok : checkTreeNode 11 72 11 [4,1,0,7,2,10,0,3,8,6] [] [] t136657 = true := by
  dsimp only [t136657, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t171952_ok]
  decide +kernel
def t136656 : CertTree := (.conflictDup 2 4 7 10)
theorem t136656_ok : checkTreeNode 11 72 11 [4,1,10,7,2,0,0,3,8,6] [] [] t136656 = true := by
  decide +kernel
def t136655 : CertTree := (.dual 30 [(1,p 0x15548314398834518828c2),(2,p 0x1544731431882c418820c2),(2,p 0x79e318a1c318818c2),(1,p 0x1e318c)] [])
theorem t136655_ok : checkTreeNode 11 72 11 [4,1,0,7,2,0,0,3,8,6] [10] [] t136655 = true := by
  decide +kernel
def t98365 : CertTree := (.conflictDup 6 8 8 10)
theorem t98365_ok : checkTreeNode 11 72 10 [6,1,0,0,0,2,3,9,8,4] [] [] t98365 = true := by
  decide +kernel
def t98364 : CertTree := (.dual 10007 [(407,p 0x2a520e29061482913c718838c2),(325,p 0x2a520e290612828f24418818c2),(1138,p 0x842048e18c4)] [])
theorem t98364_ok : checkTreeNode 11 72 10 [6,1,0,0,9,2,3,0,8,4] [] [] t98364 = true := by
  decide +kernel
def t98363 : CertTree := (.dual 28 [(2,p 0x2a520e290622394834618820c2),(1,p 0x2a520e25061e394824418820c2)] [])
theorem t98363_ok : checkTreeNode 11 72 10 [6,1,0,9,0,2,3,0,8,4] [] [] t98363 = true := by
  decide +kernel
def t98362 : CertTree := (.advance 1 3 t137222)
theorem t98362_ok : checkTreeNode 11 72 10 [6,1,9,0,0,2,3,0,8,4] [] [] t98362 = true := by
  dsimp only [t98362, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t137222_ok]
  decide +kernel
def t98361 : CertTree := (.dual 30 [(1,p 0x54a41c520c44f34518828c2),(2,p 0x54a41c420c3cd2c418820c2),(2,p 0x521034b1c318818c2),(1,p 0x162108)] [])
theorem t98361_ok : checkTreeNode 11 72 10 [6,1,0,0,0,2,3,0,8,4] [9] [] t98361 = true := by
  decide +kernel
def t97797 : CertTree := (.branch false t136675 [(2,t136676),(3,t136677),(6,t136678)])
theorem t97797_ok : checkTreeNode 11 72 10 [5,1,0,0,2,7,0,3,8,4] [] [] t97797 = true := by
  dsimp only [t97797, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t136675_ok,t136676_ok,t136677_ok,t136678_ok]
  decide +kernel
def t97796 : CertTree := (.branch false t136671 [(2,t136672),(5,t136673),(6,t136674)])
theorem t97796_ok : checkTreeNode 11 72 10 [5,1,0,7,2,0,0,3,8,4] [] [] t97796 = true := by
  dsimp only [t97796, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t136671_ok,t136672_ok,t136673_ok,t136674_ok]
  decide +kernel
def t97795 : CertTree := (.conflictDup 0 3 8 10)
theorem t97795_ok : checkTreeNode 11 72 10 [5,1,7,0,2,0,0,3,9,4] [] [] t97795 = true := by
  decide +kernel
def t97794 : CertTree := (.branch false t136667 [(3,t136668),(5,t136669),(8,t136670)])
theorem t97794_ok : checkTreeNode 11 72 10 [5,1,7,0,2,0,9,3,0,4] [] [] t97794 = true := by
  dsimp only [t97794, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t136667_ok,t136668_ok,t136669_ok,t136670_ok]
  decide +kernel
def t97793 : CertTree := (.branch false t136663 [(3,t136664),(6,t136665),(8,t136666)])
theorem t97793_ok : checkTreeNode 11 72 10 [5,1,7,0,2,9,0,3,0,4] [] [] t97793 = true := by
  dsimp only [t97793, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t136663_ok,t136664_ok,t136665_ok,t136666_ok]
  decide +kernel
def t97792 : CertTree := (.dual 30 [(1,p 0x1529282aa9062873103186),(2,p 0xa9494154473143188),(2,p 0x54a4a079e318a),(1,p 0x29291e318c)] [])
theorem t97792_ok : checkTreeNode 11 72 10 [5,1,7,9,2,0,0,3,0,4] [] [] t97792 = true := by
  decide +kernel
def t97791 : CertTree := (.dual 30 [(1,p 0xa94941554831478c41852082902),(2,p 0xa94941544731468a41842082102),(2,p 0xa94940f3c63142908),(1,p 0x52523c63182108)] [])
theorem t97791_ok : checkTreeNode 11 72 10 [5,1,7,0,2,0,0,3,0,4] [9] [] t97791 = true := by
  decide +kernel
def t97790 : CertTree := (.conflictDup 4 6 7 9)
theorem t97790_ok : checkTreeNode 11 72 10 [4,1,0,0,2,9,7,3,8,6] [] [] t97790 = true := by
  decide +kernel
def t97789 : CertTree := (.conflictDup 3 5 7 9)
theorem t97789_ok : checkTreeNode 11 72 10 [4,1,0,9,2,0,7,3,8,6] [] [] t97789 = true := by
  decide +kernel
def t97788 : CertTree := (.conflictDup 0 3 8 10)
theorem t97788_ok : checkTreeNode 11 72 10 [4,1,9,0,2,0,7,3,8,6] [] [] t97788 = true := by
  decide +kernel
def t97787 : CertTree := (.dual 30 [(1,p 0xa90628f34518828c2),(2,p 0x88e628d2c418820c2),(2,p 0x78c628b1c318818c2),(1,p 0x63182108)] [])
theorem t97787_ok : checkTreeNode 11 72 10 [4,1,0,0,2,0,7,3,8,6] [9] [] t97787 = true := by
  decide +kernel
def t97786 : CertTree := (.branch false t136659 [(2,t136660),(3,t136661),(6,t136662)])
theorem t97786_ok : checkTreeNode 11 72 10 [4,1,0,0,2,7,0,3,8,6] [] [] t97786 = true := by
  dsimp only [t97786, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t136659_ok,t136660_ok,t136661_ok,t136662_ok]
  decide +kernel
def t97785 : CertTree := (.branch false t136655 [(2,t136656),(5,t136657),(6,t136658)])
theorem t97785_ok : checkTreeNode 11 72 10 [4,1,0,7,2,0,0,3,8,6] [] [] t97785 = true := by
  dsimp only [t97785, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t136655_ok,t136656_ok,t136657_ok,t136658_ok]
  decide +kernel
def t60415 : CertTree := (.branch false t98361 [(2,t98362),(3,t98363),(4,t98364),(7,t98365)])
theorem t60415_ok : checkTreeNode 11 72 9 [6,1,0,0,0,2,3,0,8,4] [] [] t60415 = true := by
  dsimp only [t60415, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t98361_ok,t98362_ok,t98363_ok,t98364_ok,t98365_ok]
  decide +kernel
def t60414 : CertTree := (.dual 9999 [(1111,p 0xa94940949c4a4c44f24418820c2),(370,p 0xa94940949c4a4c3cb24418820c2),(371,p 0x2a4a503491c318818c2)] [])
theorem t60414_ok : checkTreeNode 11 72 9 [6,1,0,0,0,2,3,8,0,4] [] [] t60414 = true := by
  decide +kernel
def t60413 : CertTree := (.dual 17 [(1,p 0xaaa520e29061482913c718830c2),(1,p 0x55321071083091c318818c2)] [])
theorem t60413_ok : checkTreeNode 11 72 9 [6,1,0,0,8,2,3,0,0,4] [] [] t60413 = true := by
  decide +kernel
def t60412 : CertTree := (.dual 10001 [(263,p 0xaaa520e29062239483c718828c2),(1053,p 0xaaa4a0e25061e394824418820c2),(131,p 0x25290e18c4)] [])
theorem t60412_ok : checkTreeNode 11 72 9 [6,1,0,8,0,2,3,0,0,4] [] [] t60412 = true := by
  decide +kernel
def t60411 : CertTree := (.dual 10005 [(556,p 0xaaa520e29062278e41862082102),(1111,p 0x553210710830f24420c2104)] [])
theorem t60411_ok : checkTreeNode 11 72 9 [6,1,8,0,0,2,3,0,0,4] [] [] t60411 = true := by
  decide +kernel
def t60410 : CertTree := (.dual 30 [(1,p 0x1554a41c520c44f34518828c2),(2,p 0x1554a41c420c3cd2c418820c2),(2,p 0x2a521034b1c318818c2),(1,p 0x2929162108)] [])
theorem t60410_ok : checkTreeNode 11 72 9 [6,1,0,0,0,2,3,0,0,4] [8] [] t60410 = true := by
  decide +kernel
def t59992 : CertTree := (.dual 2 [(1,p 0x34631458e18c4)] [])
theorem t59992_ok : checkTreeNode 11 72 9 [5,1,0,0,2,0,7,3,8,4] [] [] t59992 = true := by
  decide +kernel
def t59991 : CertTree := (.conflictDup 4 6 6 8)
theorem t59991_ok : checkTreeNode 11 72 9 [5,1,0,0,2,8,7,3,0,4] [] [] t59991 = true := by
  decide +kernel
def t59990 : CertTree := (.conflictDup 3 5 6 8)
theorem t59990_ok : checkTreeNode 11 72 9 [5,1,0,8,2,0,7,3,0,4] [] [] t59990 = true := by
  decide +kernel
def t59989 : CertTree := (.dual 6 [(1,p 0x2a5250292722418a2c520c2904)] [])
theorem t59989_ok : checkTreeNode 11 72 9 [5,1,8,0,2,0,7,3,0,4] [] [] t59989 = true := by
  decide +kernel
def t59988 : CertTree := (.dual 30 [(1,p 0xa94940a49ca90628f34518828c2),(2,p 0xa94940a49c88e628d2c418820c2),(2,p 0x54a4a078c628b1c318818c2),(1,p 0x1494863182108)] [])
theorem t59988_ok : checkTreeNode 11 72 9 [5,1,0,0,2,0,7,3,0,4] [8] [] t59988 = true := by
  decide +kernel
def t59987 : CertTree := (.advance 4 6 t97797)
theorem t59987_ok : checkTreeNode 11 72 9 [5,1,0,0,2,7,0,3,8,4] [] [] t59987 = true := by
  dsimp only [t59987, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t97797_ok]
  decide +kernel
def t59986 : CertTree := (.dual 10001 [(833,p 0x2a5250292712930f2c518828c2),(834,p 0x15292812938b1c318818c2)] [])
theorem t59986_ok : checkTreeNode 11 72 9 [5,1,0,0,2,7,8,3,0,4] [] [] t59986 = true := by
  decide +kernel
def t59985 : CertTree := (.dual 10000 [(667,p 0x54a4a0a94730939441c834618830c2),(166,p 0x54a4a0990730839439c834618830c2),(3167,p 0x4a52)] [])
theorem t59985_ok : checkTreeNode 11 72 9 [5,1,0,8,2,7,0,3,0,4] [] [] t59985 = true := by
  decide +kernel
def t59984 : CertTree := (.conflictDup 1 3 4 6)
theorem t59984_ok : checkTreeNode 11 72 9 [5,1,8,0,2,7,0,3,0,4] [] [] t59984 = true := by
  decide +kernel
def t59983 : CertTree := (.dual 30 [(1,p 0xa94941528e610728f34518828c2),(2,p 0xa94941520e60e728d2c418820c2),(2,p 0x54a4a078e730b1c318818c2),(1,p 0x14948739c2108)] [])
theorem t59983_ok : checkTreeNode 11 72 9 [5,1,0,0,2,7,0,3,0,4] [8] [] t59983 = true := by
  decide +kernel
def t59982 : CertTree := (.advance 3 5 t97796)
theorem t59982_ok : checkTreeNode 11 72 9 [5,1,0,7,2,0,0,3,8,4] [] [] t59982 = true := by
  dsimp only [t59982, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t97796_ok]
  decide +kernel
def t59981 : CertTree := (.dual 10000 [(278,p 0x54a4a0524e54931441882c518828c2),(833,p 0x54a4a0524e44831439882c518828c2),(2500,p 0x4a52)] [])
theorem t59981_ok : checkTreeNode 11 72 9 [5,1,0,7,2,0,8,3,0,4] [] [] t59981 = true := by
  decide +kernel
def t59980 : CertTree := (.dual 10000 [(667,p 0x54a4a0a94730939441c834618830c2),(166,p 0x54a4a0990730839439c834618830c2),(3167,p 0x4a52)] [])
theorem t59980_ok : checkTreeNode 11 72 9 [5,1,0,7,2,8,0,3,0,4] [] [] t59980 = true := by
  decide +kernel
def t59979 : CertTree := (.conflictDup 1 3 3 5)
theorem t59979_ok : checkTreeNode 11 72 9 [5,1,8,7,2,0,0,3,0,4] [] [] t59979 = true := by
  decide +kernel
def t59978 : CertTree := (.dual 30 [(1,p 0xa949415548314398834518828c2),(2,p 0xa94941544731431882c418820c2),(2,p 0x54a4a079e318a1c318818c2),(1,p 0x29291e318c)] [])
theorem t59978_ok : checkTreeNode 11 72 9 [5,1,0,7,2,0,0,3,0,4] [8] [] t59978 = true := by
  decide +kernel
def t59977 : CertTree := (.branch false t97791 [(3,t97792),(5,t97793),(6,t97794),(8,t97795)])
theorem t59977_ok : checkTreeNode 11 72 9 [5,1,7,0,2,0,0,3,0,4] [] [] t59977 = true := by
  dsimp only [t59977, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t97791_ok,t97792_ok,t97793_ok,t97794_ok,t97795_ok]
  decide +kernel
def t59976 : CertTree := (.dual 2 [(1,p 0x34631458e18c4)] [])
theorem t59976_ok : checkTreeNode 11 72 9 [4,1,0,0,2,0,8,3,7,6] [] [] t59976 = true := by
  decide +kernel
def t59975 : CertTree := (.conflictDup 4 6 7 9)
theorem t59975_ok : checkTreeNode 11 72 9 [4,1,0,0,2,8,0,3,7,6] [] [] t59975 = true := by
  decide +kernel
def t59974 : CertTree := (.conflictDup 3 5 7 9)
theorem t59974_ok : checkTreeNode 11 72 9 [4,1,0,8,2,0,0,3,7,6] [] [] t59974 = true := by
  decide +kernel
def t59973 : CertTree := (.conflictDup 0 3 8 10)
theorem t59973_ok : checkTreeNode 11 72 9 [4,1,8,0,2,0,0,3,7,6] [] [] t59973 = true := by
  decide +kernel
def t59972 : CertTree := (.dual 30 [(1,p 0x2aa90628f34518828c2),(2,p 0x2a88e628d2c418820c2),(2,p 0x1e78c628b1c318818c2),(1,p 0x3c63182108)] [])
theorem t59972_ok : checkTreeNode 11 72 9 [4,1,0,0,2,0,0,3,7,6] [8] [] t59972 = true := by
  decide +kernel
def t59971 : CertTree := (.branch false t97787 [(2,t97788),(3,t97789),(5,t97790)])
theorem t59971_ok : checkTreeNode 11 72 9 [4,1,0,0,2,0,7,3,8,6] [] [] t59971 = true := by
  dsimp only [t59971, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t97787_ok,t97788_ok,t97789_ok,t97790_ok]
  decide +kernel
def t59970 : CertTree := (.conflictDup 4 6 6 8)
theorem t59970_ok : checkTreeNode 11 72 9 [4,1,0,0,2,8,7,3,0,6] [] [] t59970 = true := by
  decide +kernel
def t59969 : CertTree := (.conflictDup 3 5 6 8)
theorem t59969_ok : checkTreeNode 11 72 9 [4,1,0,8,2,0,7,3,0,6] [] [] t59969 = true := by
  decide +kernel
def t59968 : CertTree := (.dual 9 [(1,p 0x54a4a0524e44831468a41852082902),(2,p 0x94a4318c),(1,p 0x4a52)] [])
theorem t59968_ok : checkTreeNode 11 72 9 [4,1,8,0,2,0,7,3,0,6] [] [] t59968 = true := by
  decide +kernel
def t59967 : CertTree := (.dual 30 [(1,p 0xa94940a49ca90628f34518828c2),(2,p 0xa94940a49c88e628d2c418820c2),(2,p 0x54a4a078c628b1c318818c2),(1,p 0x1494863182108)] [])
theorem t59967_ok : checkTreeNode 11 72 9 [4,1,0,0,2,0,7,3,0,6] [8] [] t59967 = true := by
  decide +kernel
def t59966 : CertTree := (.advance 4 6 t97786)
theorem t59966_ok : checkTreeNode 11 72 9 [4,1,0,0,2,7,0,3,8,6] [] [] t59966 = true := by
  dsimp only [t59966, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t97786_ok]
  decide +kernel
def t59965 : CertTree := (.dual 30 [(1,p 0x2a5250292714930f34518828c2),(2,p 0x15292814938d2c418820c2),(2,p 0xa94940b1c318818c2),(1,p 0xa4a42108)] [])
theorem t59965_ok : checkTreeNode 11 72 9 [4,1,0,0,2,7,8,3,0,6] [] [] t59965 = true := by
  decide +kernel
def t59964 : CertTree := (.dual 23 [(1,p 0x54a4a0a94730839441c834618830c2),(1,p 0x54a4a0a92730839441c834618828c2)] [])
theorem t59964_ok : checkTreeNode 11 72 9 [4,1,0,8,2,7,0,3,0,6] [] [] t59964 = true := by
  decide +kernel
def t59963 : CertTree := (.conflictDup 1 3 4 6)
theorem t59963_ok : checkTreeNode 11 72 9 [4,1,8,0,2,7,0,3,0,6] [] [] t59963 = true := by
  decide +kernel
def t59962 : CertTree := (.dual 30 [(1,p 0xa94941528e610728f34518828c2),(2,p 0xa94941520e60e728d2c418820c2),(2,p 0x54a4a078e730b1c318818c2),(1,p 0x14948739c2108)] [])
theorem t59962_ok : checkTreeNode 11 72 9 [4,1,0,0,2,7,0,3,0,6] [8] [] t59962 = true := by
  decide +kernel
def t59961 : CertTree := (.advance 3 5 t97785)
theorem t59961_ok : checkTreeNode 11 72 9 [4,1,0,7,2,0,0,3,8,6] [] [] t59961 = true := by
  dsimp only [t59961, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t97785_ok]
  decide +kernel
def t59960 : CertTree := (.dual 10000 [(889,p 0x54a4a0524e4c831441882c518828c2),(222,p 0x54a4a0524e44631431882c518828c2),(2445,p 0x4a52)] [])
theorem t59960_ok : checkTreeNode 11 72 9 [4,1,0,7,2,0,8,3,0,6] [] [] t59960 = true := by
  decide +kernel
def t59959 : CertTree := (.dual 23 [(1,p 0x54a4a0a94730839441c834618830c2),(1,p 0x54a4a0a92730839441c834618828c2)] [])
theorem t59959_ok : checkTreeNode 11 72 9 [4,1,0,7,2,8,0,3,0,6] [] [] t59959 = true := by
  decide +kernel
def t59958 : CertTree := (.conflictDup 1 3 3 5)
theorem t59958_ok : checkTreeNode 11 72 9 [4,1,8,7,2,0,0,3,0,6] [] [] t59958 = true := by
  decide +kernel
def t59957 : CertTree := (.dual 30 [(1,p 0xa949415548314398834518828c2),(2,p 0xa94941544731431882c418820c2),(2,p 0x54a4a079e318a1c318818c2),(1,p 0x29291e318c)] [])
theorem t59957_ok : checkTreeNode 11 72 9 [4,1,0,7,2,0,0,3,0,6] [8] [] t59957 = true := by
  decide +kernel
def t30791 : CertTree := (.branch false t60410 [(2,t60411),(3,t60412),(4,t60413),(7,t60414),(8,t60415)])
theorem t30791_ok : checkTreeNode 11 72 8 [6,1,0,0,0,2,3,0,0,4] [] [] t30791 = true := by
  dsimp only [t30791, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t60410_ok,t60411_ok,t60412_ok,t60413_ok,t60414_ok,t60415_ok]
  decide +kernel
def t30521 : CertTree := (.dual 2 [(1,p 0x1134631458e18c4)] [])
theorem t30521_ok : checkTreeNode 11 72 8 [5,1,0,0,2,0,0,3,7,4] [] [] t30521 = true := by
  decide +kernel
def t30520 : CertTree := (.branch false t59988 [(2,t59989),(3,t59990),(5,t59991),(8,t59992)])
theorem t30520_ok : checkTreeNode 11 72 8 [5,1,0,0,2,0,7,3,0,4] [] [] t30520 = true := by
  dsimp only [t30520, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t59988_ok,t59989_ok,t59990_ok,t59991_ok,t59992_ok]
  decide +kernel
def t30519 : CertTree := (.branch false t59983 [(2,t59984),(3,t59985),(6,t59986),(8,t59987)])
theorem t30519_ok : checkTreeNode 11 72 8 [5,1,0,0,2,7,0,3,0,4] [] [] t30519 = true := by
  dsimp only [t30519, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t59983_ok,t59984_ok,t59985_ok,t59986_ok,t59987_ok]
  decide +kernel
def t30518 : CertTree := (.branch false t59978 [(2,t59979),(5,t59980),(6,t59981),(8,t59982)])
theorem t30518_ok : checkTreeNode 11 72 8 [5,1,0,7,2,0,0,3,0,4] [] [] t30518 = true := by
  dsimp only [t30518, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t59978_ok,t59979_ok,t59980_ok,t59981_ok,t59982_ok]
  decide +kernel
def t30517 : CertTree := (.advance 1 3 t59977)
theorem t30517_ok : checkTreeNode 11 72 8 [5,1,7,0,2,0,0,3,0,4] [] [] t30517 = true := by
  dsimp only [t30517, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t59977_ok]
  decide +kernel
def t30516 : CertTree := (.dual 30 [(1,p 0x1529282aa90628f34518828c2),(2,p 0x1529282a88e628d2c418820c2),(2,p 0x1529281e78c628b1c318818c2),(1,p 0x52523c63182108)] [])
theorem t30516_ok : checkTreeNode 11 72 8 [5,1,0,0,2,0,0,3,0,4] [7] [] t30516 = true := by
  decide +kernel
def t30515 : CertTree := (.branch false t59972 [(2,t59973),(3,t59974),(5,t59975),(6,t59976)])
theorem t30515_ok : checkTreeNode 11 72 8 [4,1,0,0,2,0,0,3,7,6] [] [] t30515 = true := by
  dsimp only [t30515, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t59972_ok,t59973_ok,t59974_ok,t59975_ok,t59976_ok]
  decide +kernel
def t30514 : CertTree := (.branch false t59967 [(2,t59968),(3,t59969),(5,t59970),(8,t59971)])
theorem t30514_ok : checkTreeNode 11 72 8 [4,1,0,0,2,0,7,3,0,6] [] [] t30514 = true := by
  dsimp only [t30514, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t59967_ok,t59968_ok,t59969_ok,t59970_ok,t59971_ok]
  decide +kernel
def t30513 : CertTree := (.branch false t59962 [(2,t59963),(3,t59964),(6,t59965),(8,t59966)])
theorem t30513_ok : checkTreeNode 11 72 8 [4,1,0,0,2,7,0,3,0,6] [] [] t30513 = true := by
  dsimp only [t30513, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t59962_ok,t59963_ok,t59964_ok,t59965_ok,t59966_ok]
  decide +kernel
def t30512 : CertTree := (.branch false t59957 [(2,t59958),(5,t59959),(6,t59960),(8,t59961)])
theorem t30512_ok : checkTreeNode 11 72 8 [4,1,0,7,2,0,0,3,0,6] [] [] t30512 = true := by
  dsimp only [t30512, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t59957_ok,t59958_ok,t59959_ok,t59960_ok,t59961_ok]
  decide +kernel
def t30511 : CertTree := (.dual 20 [(2,p 0xa94941544831468a41852082902),(1,p 0xa9494113463142908),(1,p 0x4c94a089a318a),(2,p 0x94a4318c)] [])
theorem t30511_ok : checkTreeNode 11 72 8 [4,1,7,0,2,0,0,3,0,6] [] [] t30511 = true := by
  decide +kernel
def t30510 : CertTree := (.dual 30 [(1,p 0x1529282aa90628f34518828c2),(2,p 0x1529282a88e628d2c418820c2),(2,p 0x1529281e78c628b1c318818c2),(1,p 0x52523c63182108)] [])
theorem t30510_ok : checkTreeNode 11 72 8 [4,1,0,0,2,0,0,3,0,6] [7] [] t30510 = true := by
  decide +kernel
def t12797 : CertTree := (.dual 9998 [(476,p 0xa94838a418a9e78e3109),(476,p 0xa94838a41879e4883109),(477,p 0x123863105),(238,p 0x3863105)] [])
theorem t12797_ok : checkTreeNode 11 72 7 [0,1,0,0,0,2,3,0,6,4] [] [] t12797 = true := by
  decide +kernel
def t12796 : CertTree := (.dual 30 [(1,p 0x15292814938a49889e68a310b),(2,p 0xa94940a49c79a5883109),(2,p 0x54a4a06963863107),(1,p 0xa4a45884205),(9,p 0x3)] [])
theorem t12796_ok : checkTreeNode 11 72 7 [0,1,0,0,0,2,3,6,0,4] [] [] t12796 = true := by
  decide +kernel
def t12795 : CertTree := (.dual 9999 [(571,p 0x1554a41c520c29051e68c310d),(858,p 0x1529081a3863107),(285,p 0x5484203863105),(286,p 0x9908405),(2857,p 0x3)] [])
theorem t12795_ok : checkTreeNode 11 72 7 [0,1,0,0,6,2,3,0,0,4] [] [] t12795 = true := by
  decide +kernel
def t12794 : CertTree := (.dual 9999 [(667,p 0x1554a41c4a0c3c729058a3109),(666,p 0x1554a41c420c3c72905883109),(1334,p 0x129483),(3333,p 0x3)] [])
theorem t12794_ok : checkTreeNode 11 72 7 [0,1,0,6,0,2,3,0,0,4] [] [] t12794 = true := by
  decide +kernel
def t12793 : CertTree := (.dual 10005 [(556,p 0x1554a41c520c44f1c830c4109),(1111,p 0x154c841c420c3c91083084107),(4444,p 0x3)] [])
theorem t12793_ok : checkTreeNode 11 72 7 [0,1,6,0,0,2,3,0,0,4] [] [] t12793 = true := by
  decide +kernel
def t12792 : CertTree := (.advance 0 2 t30791)
theorem t12792_ok : checkTreeNode 11 72 7 [6,1,0,0,0,2,3,0,0,4] [] [] t12792 = true := by
  dsimp only [t12792, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t30791_ok]
  decide +kernel
def t12791 : CertTree := (.dual 30 [(1,p 0x2aa94838a41889e68a310b),(2,p 0x2aa94838841879a5883109),(2,p 0x54a4206963863107),(1,p 0xa4a45884205),(9,p 0x3)] [])
theorem t12791_ok : checkTreeNode 11 72 7 [0,1,0,0,0,2,3,0,0,4] [6] [] t12791 = true := by
  decide +kernel
def t12643 : CertTree := (.dual 9999 [(571,p 0x2a51cc28e51e68c310d),(858,p 0x1e39cc1ce51a3863107),(285,p 0x3863105),(286,p 0x5),(2857,p 0x3)] [])
theorem t12643_ok : checkTreeNode 11 72 7 [0,1,0,0,2,5,0,3,6,4] [] [] t12643 = true := by
  decide +kernel
def t12642 : CertTree := (.dual 30 [(1,p 0x54a4a0524e29261e68a310b),(2,p 0x2a525029271a5883109),(2,p 0x152928163863107),(1,p 0x2929084205),(9,p 0x3)] [])
theorem t12642_ok : checkTreeNode 11 72 7 [0,1,0,0,2,5,6,3,0,4] [] [] t12642 = true := by
  decide +kernel
def t12641 : CertTree := (.dual 9999 [(571,p 0xa94941528e614728739068c310d),(858,p 0x54a4a078e73073943863107),(285,p 0xa4a43863105),(286,p 0x129485),(2857,p 0x3)] [])
theorem t12641_ok : checkTreeNode 11 72 7 [0,1,0,6,2,5,0,3,0,4] [] [] t12641 = true := by
  decide +kernel
def t12640 : CertTree := (.conflictDup 1 3 4 6)
theorem t12640_ok : checkTreeNode 11 72 7 [0,1,6,0,2,5,0,3,0,4] [] [] t12640 = true := by
  decide +kernel
def t12639 : CertTree := (.conflictDup 0 2 4 6)
theorem t12639_ok : checkTreeNode 11 72 7 [6,1,0,0,2,5,0,3,0,4] [] [] t12639 = true := by
  decide +kernel
def t12638 : CertTree := (.dual 30 [(1,p 0x1529282a51cc20e51e68a310b),(2,p 0x1529282a41cc1ce51a5883109),(2,p 0xa94940f1ce6163863107),(1,p 0x52521ce7084205),(9,p 0x3)] [])
theorem t12638_ok : checkTreeNode 11 72 7 [0,1,0,0,2,5,0,3,0,4] [6] [] t12638 = true := by
  decide +kernel
def t12637 : CertTree := (.branch false t30516 [(2,t30517),(3,t30518),(5,t30519),(6,t30520),(8,t30521)])
theorem t12637_ok : checkTreeNode 11 72 7 [5,1,0,0,2,0,0,3,0,4] [] [] t12637 = true := by
  dsimp only [t12637, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t30516_ok,t30517_ok,t30518_ok,t30519_ok,t30520_ok,t30521_ok]
  decide +kernel
def t12636 : CertTree := (.branch false t30510 [(2,t30511),(3,t30512),(5,t30513),(6,t30514),(8,t30515)])
theorem t12636_ok : checkTreeNode 11 72 7 [4,1,0,0,2,0,0,3,0,6] [] [] t12636 = true := by
  dsimp only [t12636, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t30510_ok,t30511_ok,t30512_ok,t30513_ok,t30514_ok,t30515_ok]
  decide +kernel
def t12635 : CertTree := (.dual 10001 [(189,p 0x2a529229482a992629134618828c2),(188,p 0x2a529229482a992628f2c518828c2),(566,p 0x2a529229482268c628b1c318818c2),(2265,p 0x15294914a41134631458e18c4)] [])
theorem t12635_ok : checkTreeNode 11 72 7 [4,1,0,0,2,0,0,3,6,0] [] [] t12635 = true := by
  decide +kernel
def t12634 : CertTree := (.dual 10002 [(536,p 0x2aa94940a49c990628d2c518828c2),(535,p 0x2aa94940a49c990628d2c418820c2),(358,p 0x2aa94940a49c88c628b24318818c2),(357,p 0x5494a42108),(3928,p 0x5294)] [])
theorem t12634_ok : checkTreeNode 11 72 7 [4,1,0,0,2,0,6,3,0,0] [] [] t12634 = true := by
  decide +kernel
def t12633 : CertTree := (.dual 9999 [(714,p 0x2aa94941528e614729134618830c2),(1429,p 0x5494a418c6),(1428,p 0x2a4a52),(2858,p 0x5294)] [])
theorem t12633_ok : checkTreeNode 11 72 7 [4,1,0,0,2,6,0,3,0,0] [] [] t12633 = true := by
  decide +kernel
def t12632 : CertTree := (.dual 9999 [(370,p 0x2aa9494154c831441882c518828c2),(741,p 0x2aa94941544731439882c518828c2),(1111,p 0x5494a4318c),(1852,p 0x2a4a52)] [])
theorem t12632_ok : checkTreeNode 11 72 7 [4,1,0,6,2,0,0,3,0,0] [] [] t12632 = true := by
  decide +kernel
def t12631 : CertTree := (.dual 10003 [(870,p 0x2aa94941344731468a41852082902),(1304,p 0x2a99294113463142108),(869,p 0xaa64a503c63182108),(1305,p 0x1525291e318c),(3913,p 0x5294)] [])
theorem t12631_ok : checkTreeNode 11 72 7 [4,1,6,0,2,0,0,3,0,0] [] [] t12631 = true := by
  decide +kernel
def t12630 : CertTree := (.dual 30 [(1,p 0x55529282aa90628f34518828c2),(2,p 0x55529282a88e628d2c418820c2),(2,p 0x55529281e78c628b1c318818c2),(1,p 0x2a52523c63182108),(9,p 0x5294)] [])
theorem t12630_ok : checkTreeNode 11 72 7 [4,1,0,0,2,0,0,3,0,0] [6] [] t12630 = true := by
  decide +kernel
def t4053 : CertTree := (.branch false t12791 [(0,t12792),(2,t12793),(3,t12794),(4,t12795),(7,t12796),(8,t12797)])
theorem t4053_ok : checkTreeNode 11 72 6 [0,1,0,0,0,2,3,0,0,4] [] [] t4053 = true := by
  dsimp only [t4053, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t12791_ok,t12792_ok,t12793_ok,t12794_ok,t12795_ok,t12796_ok,t12797_ok]
  decide +kernel
def t3977 : CertTree := (.dual 2 [(1,p 0x44d18c5163863105)] [])
theorem t3977_ok : checkTreeNode 11 72 6 [0,1,0,0,2,0,0,3,5,4] [] [] t3977 = true := by
  decide +kernel
def t3976 : CertTree := (.dual 10002 [(1176,p 0x15292814939120c51a58a3107),(295,p 0x15292814939120c5165863107),(294,p 0x54a4a05863185),(1176,p 0x3)] [])
theorem t3976_ok : checkTreeNode 11 72 6 [0,1,0,0,2,0,5,3,0,4] [] [] t3976 = true := by
  decide +kernel
def t3975 : CertTree := (.branch false t12638 [(0,t12639),(2,t12640),(3,t12641),(6,t12642),(8,t12643)])
theorem t3975_ok : checkTreeNode 11 72 6 [0,1,0,0,2,5,0,3,0,4] [] [] t3975 = true := by
  dsimp only [t3975, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t12638_ok,t12639_ok,t12640_ok,t12641_ok,t12642_ok,t12643_ok]
  decide +kernel
def t3974 : CertTree := (.dual 10002 [(426,p 0x1529282a990628831068c310b),(212,p 0x1529282a990628831058a310b),(426,p 0x1529282a88e628631058a3109),(213,p 0x1525280c6305),(2340,p 0x129485)] [])
theorem t3974_ok : checkTreeNode 11 72 6 [0,1,0,5,2,0,0,3,0,4] [] [] t3974 = true := by
  decide +kernel
def t3973 : CertTree := (.dual 10001 [(667,p 0x1529282a890628d18830c410b),(333,p 0x1529282a890628b14830a4107),(111,p 0x1529282268c628b14830a4107),(889,p 0x1529282268c6287),(2667,p 0x3)] [])
theorem t3973_ok : checkTreeNode 11 72 6 [0,1,5,0,2,0,0,3,0,4] [] [] t3973 = true := by
  decide +kernel
def t3972 : CertTree := (.advance 0 2 t12637)
theorem t3972_ok : checkTreeNode 11 72 6 [5,1,0,0,2,0,0,3,0,4] [] [] t3972 = true := by
  dsimp only [t3972, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t12637_ok]
  decide +kernel
def t3971 : CertTree := (.dual 30 [(1,p 0x2a525055520c51e68a310b),(2,p 0x2a52505511cc51a5883109),(2,p 0x2a52503cf18c5163863107),(1,p 0x14948f18c6084205),(9,p 0x3)] [])
theorem t3971_ok : checkTreeNode 11 72 6 [0,1,0,0,2,0,0,3,0,4] [5] [] t3971 = true := by
  decide +kernel
def t3970 : CertTree := (.branch false t12630 [(2,t12631),(3,t12632),(5,t12633),(6,t12634),(8,t12635),(9,t12636)])
theorem t3970_ok : checkTreeNode 11 72 6 [4,1,0,0,2,0,0,3,0,0] [] [] t3970 = true := by
  dsimp only [t3970, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t12630_ok,t12631_ok,t12632_ok,t12633_ok,t12634_ok,t12635_ok,t12636_ok]
  decide +kernel
def t946 : CertTree := (.advance 5 7 t4053)
theorem t946_ok : checkTreeNode 11 72 5 [0,1,0,0,0,2,3,0,0,4] [] [] t946 = true := by
  dsimp only [t946, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t4053_ok]
  decide +kernel
def t945 : CertTree := (.dual 9999 [(833,p 0x54a524a94838a41889e68a310b),(278,p 0x54a52499283894187924883107),(139,p 0xa5283863105),(4722,p 0x14a503)] [])
theorem t945_ok : checkTreeNode 11 72 5 [0,1,0,0,0,2,3,0,4,0] [] [] t945 = true := by
  decide +kernel
def t944 : CertTree := (.dual 30 [(1,p 0x555292814938a49889e68a310b),(2,p 0x2aa94940a49c79a5883109),(2,p 0x1554a4a06963863107),(1,p 0x54a4a45884205),(9,p 0x14a503)] [])
theorem t944_ok : checkTreeNode 11 72 5 [0,1,0,0,0,2,3,4,0,0] [] [] t944 = true := by
  decide +kernel
def t943 : CertTree := (.dual 30 [(1,p 0x55554a41c520c21051e68a310b),(2,p 0x2aaaa520e21061a5883109),(2,p 0x5552908163863107),(1,p 0x152929084205),(9,p 0x14a503)] [])
theorem t943_ok : checkTreeNode 11 72 5 [0,1,0,0,4,2,3,0,0,0] [] [] t943 = true := by
  decide +kernel
def t942 : CertTree := (.dual 9999 [(667,p 0x55554a41c4a0c3c729058a3109),(666,p 0x55554a41c420c3c72905883109),(1334,p 0xa929483),(3333,p 0x14a503)] [])
theorem t942_ok : checkTreeNode 11 72 5 [0,1,0,4,0,2,3,0,0,0] [] [] t942 = true := by
  decide +kernel
def t941 : CertTree := (.conflictDup 1 3 5 7)
theorem t941_ok : checkTreeNode 11 72 5 [0,1,4,0,0,2,3,0,0,0] [] [] t941 = true := by
  decide +kernel
def t940 : CertTree := (.conflictDup 0 2 5 7)
theorem t940_ok : checkTreeNode 11 72 5 [4,1,0,0,0,2,3,0,0,0] [] [] t940 = true := by
  decide +kernel
def t939 : CertTree := (.dual 30 [(1,p 0xaaaa94838a41889e68a310b),(2,p 0xaaaa94838841879a5883109),(2,p 0x1554a4206963863107),(1,p 0x54a4a45884205),(9,p 0x14a503)] [])
theorem t939_ok : checkTreeNode 11 72 5 [0,1,0,0,0,2,3,0,0,0] [4] [] t939 = true := by
  decide +kernel
def t913 : CertTree := (.branch false t3971 [(0,t3972),(2,t3973),(3,t3974),(5,t3975),(6,t3976),(8,t3977)])
theorem t913_ok : checkTreeNode 11 72 5 [0,1,0,0,2,0,0,3,0,4] [] [] t913 = true := by
  dsimp only [t913, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t3971_ok,t3972_ok,t3973_ok,t3974_ok,t3975_ok,t3976_ok,t3977_ok]
  decide +kernel
def t912 : CertTree := (.dual 10004 [(302,p 0x54a524529055528c52268c310b),(34,p 0x54a524529055324c51a58a310b),(1812,p 0x54a52452904cd18c5163863107),(469,p 0x15294914a40d18c5163863105),(604,p 0x2a529218c60a4205)] [])
theorem t912_ok : checkTreeNode 11 72 5 [0,1,0,0,2,0,0,3,4,0] [] [] t912 = true := by
  decide +kernel
def t911 : CertTree := (.dual 10000 [(256,p 0x555292814939324c51e58a3109),(1026,p 0x55529281493911cc51a5883109),(256,p 0x55529281493911cc5163863107),(257,p 0xa929485),(3590,p 0x14a503)] [])
theorem t911_ok : checkTreeNode 11 72 5 [0,1,0,0,2,0,4,3,0,0] [] [] t911 = true := by
  decide +kernel
def t910 : CertTree := (.dual 9999 [(571,p 0x55529282a51cc28e51e68c310d),(858,p 0x55529281e39cc1ce51a3863107),(285,p 0x54a4a43863105),(286,p 0xa929485),(2857,p 0x14a503)] [])
theorem t910_ok : checkTreeNode 11 72 5 [0,1,0,0,2,4,0,3,0,0] [] [] t910 = true := by
  decide +kernel
def t909 : CertTree := (.dual 10002 [(370,p 0x55529282a990628831068c310d),(618,p 0x55529282a88e628731058a310b),(61,p 0xaaa4a503cd18c50c6205),(247,p 0x155494a078c6305),(432,p 0x54a4a478c6305),(247,p 0x1529290e7385),(62,p 0xa949485),(1296,p 0xa929485)] [])
theorem t909_ok : checkTreeNode 11 72 5 [0,1,0,4,2,0,0,3,0,0] [] [] t909 = true := by
  decide +kernel
def t908 : CertTree := (.dual 10001 [(667,p 0x55529282a890628d14830a410b),(666,p 0x55529282678e628b14830a4107),(1334,p 0x1529291e68c6287),(666,p 0x14a503)] [])
theorem t908_ok : checkTreeNode 11 72 5 [0,1,4,0,2,0,0,3,0,0] [] [] t908 = true := by
  decide +kernel
def t907 : CertTree := (.advance 0 2 t3970)
theorem t907_ok : checkTreeNode 11 72 5 [4,1,0,0,2,0,0,3,0,0] [] [] t907 = true := by
  dsimp only [t907, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t3970_ok]
  decide +kernel
def t906 : CertTree := (.dual 30 [(1,p 0xaaa525055520c51e68a310b),(2,p 0xaaa52505511cc51a5883109),(2,p 0xaaa52503cf18c5163863107),(1,p 0xa94948f18c6084205),(9,p 0x14a503)] [])
theorem t906_ok : checkTreeNode 11 72 5 [0,1,0,0,2,0,0,3,0,0] [4] [] t906 = true := by
  decide +kernel
def t154 : CertTree := (.branch false t939 [(0,t940),(2,t941),(3,t942),(4,t943),(7,t944),(8,t945),(9,t946)])
theorem t154_ok : checkTreeNode 11 72 4 [0,1,0,0,0,2,3,0,0,0] [] [] t154 = true := by
  dsimp only [t154, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t939_ok,t940_ok,t941_ok,t942_ok,t943_ok,t944_ok,t945_ok,t946_ok]
  decide +kernel
def t153 : CertTree := (.dual 9999 [(571,p 0xaaaaaa51cc28e51e68c310d),(858,p 0xaaaa9e39cc1ce51a3863107),(285,p 0x155484203863105),(286,p 0x2a9908405),(2857,p 0x14a503)] [])
theorem t153_ok : checkTreeNode 11 72 4 [0,1,0,0,3,2,0,0,0,0] [] [] t153 = true := by
  decide +kernel
def t151 : CertTree := (.dual 16 [(1,p 0xaaaaa649cc3cd18830c4109),(1,p 0xaaaaa241cc3c91083084107),(1,p 0xaaaa9e39cc3491083084107),(1,p 0x55544f1ce60c5287),(3,p 0x14a503),(2,p 0x5294)] [])
theorem t151_ok : checkTreeNode 11 72 4 [0,1,3,0,0,2,0,0,0,0] [] [] t151 = true := by
  decide +kernel
def t149 : CertTree := (.dual 30 [(1,p 0x1555554a39889e68a310b),(2,p 0x1555554839879a5883109),(2,p 0x155553c73986963863107),(1,p 0xa94948739c5884205),(9,p 0x14a503)] [])
theorem t149_ok : checkTreeNode 11 72 4 [0,1,0,0,0,2,0,0,0,0] [3] [] t149 = true := by
  decide +kernel
def t146 : CertTree := (.branch false t906 [(0,t907),(2,t908),(3,t909),(5,t910),(6,t911),(8,t912),(9,t913)])
theorem t146_ok : checkTreeNode 11 72 4 [0,1,0,0,2,0,0,3,0,0] [] [] t146 = true := by
  dsimp only [t146, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t906_ok,t907_ok,t908_ok,t909_ok,t910_ok,t911_ok,t912_ok,t913_ok]
  decide +kernel
end Pure11L72
