import Pure11L72C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000

namespace Pure11L72
open LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge
open LeapsInBounds.Golomb
def t224220 : CertTree := (.conflictDup 0 4 7 10)
theorem t224220_ok : checkTreeNode 11 72 15 [6,1,10,9,13,3,2,14,8,4] [] [] t224220 = true := by
  decide +kernel
def t224219 : CertTree := (.dual 30 [(1,p 0xa94838a418420a),(2,p 0x54a41c420c),(2,p 0x5210)] [])
theorem t224219_ok : checkTreeNode 11 72 15 [6,1,10,9,13,3,2,0,8,4] [14] [] t224219 = true := by
  decide +kernel
def t224218 : CertTree := (.conflictDup 3 7 7 10)
theorem t224218_ok : checkTreeNode 11 72 15 [6,1,0,8,3,10,2,14,5,4] [] [] t224218 = true := by
  decide +kernel
def t224217 : CertTree := (.conflictDup 1 3 4 7)
theorem t224217_ok : checkTreeNode 11 72 15 [6,1,14,8,3,10,2,0,5,4] [] [] t224217 = true := by
  decide +kernel
def t224216 : CertTree := (.dual 30 [(1,p 0xa94838a418420a34518828c2),(2,p 0x54a41c420c2c418820c2),(2,p 0x52101c318818c2)] [])
theorem t224216_ok : checkTreeNode 11 72 15 [6,1,0,8,3,10,2,0,5,4] [14] [] t224216 = true := by
  decide +kernel
def t216263 : CertTree := (.conflictDup 0 4 5 9)
theorem t216263_ok : checkTreeNode 11 72 14 [6,1,10,9,0,3,2,13,8,4] [] [] t216263 = true := by
  decide +kernel
def t216262 : CertTree := (.branch false t224219 [(7,t224220)])
theorem t216262_ok : checkTreeNode 11 72 14 [6,1,10,9,13,3,2,0,8,4] [] [] t216262 = true := by
  dsimp only [t216262, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t224219_ok,t224220_ok]
  decide +kernel
def t216261 : CertTree := (.dual 30 [(1,p 0x1529071483111ca40c51852882942),(2,p 0x54a41c420c3c62902946),(2,p 0x29081a2948),(1,p 0x294a)] [])
theorem t216261_ok : checkTreeNode 11 72 14 [6,1,10,9,0,3,2,0,8,4] [13] [] t216261 = true := by
  decide +kernel
def t216260 : CertTree := (.conflictDup 1 4 7 9)
theorem t216260_ok : checkTreeNode 11 72 14 [6,1,9,11,0,3,2,13,8,4] [] [] t216260 = true := by
  decide +kernel
def t216259 : CertTree := (.conflictDup 0 3 4 6)
theorem t216259_ok : checkTreeNode 11 72 14 [6,1,9,11,13,3,2,0,8,4] [] [] t216259 = true := by
  decide +kernel
def t216258 : CertTree := (.dual 30 [(1,p 0x1529071483111ca40c51852882942),(2,p 0x54a41c420c3c62902946),(2,p 0x29081a2948),(1,p 0x294a)] [])
theorem t216258_ok : checkTreeNode 11 72 14 [6,1,9,11,0,3,2,0,8,4] [13] [] t216258 = true := by
  decide +kernel
def t216257 : CertTree := (.conflictDup 5 7 7 9)
theorem t216257_ok : checkTreeNode 11 72 14 [6,1,0,8,3,13,2,10,5,4] [] [] t216257 = true := by
  decide +kernel
def t216256 : CertTree := (.conflictDup 2 4 6 10)
theorem t216256_ok : checkTreeNode 11 72 14 [6,1,13,8,3,0,2,10,5,4] [] [] t216256 = true := by
  decide +kernel
def t216255 : CertTree := (.dual 30 [(1,p 0x548314398834518828c2),(2,p 0x44731431882c418820c2),(2,p 0x1e318a1c318818c2),(1,p 0x318c)] [])
theorem t216255_ok : checkTreeNode 11 72 14 [6,1,0,8,3,0,2,10,5,4] [13] [] t216255 = true := by
  decide +kernel
def t216254 : CertTree := (.branch false t224216 [(2,t224217),(7,t224218)])
theorem t216254_ok : checkTreeNode 11 72 14 [6,1,0,8,3,10,2,0,5,4] [] [] t216254 = true := by
  dsimp only [t216254, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t224216_ok,t224217_ok,t224218_ok]
  decide +kernel
def t216253 : CertTree := (.conflictDup 5 7 7 9)
theorem t216253_ok : checkTreeNode 11 72 14 [5,1,0,9,3,13,2,8,7,4] [] [] t216253 = true := by
  decide +kernel
def t216252 : CertTree := (.conflictDup 0 3 7 10)
theorem t216252_ok : checkTreeNode 11 72 14 [5,1,13,9,3,0,2,8,7,4] [] [] t216252 = true := by
  decide +kernel
def t216251 : CertTree := (.dual 30 [(1,p 0x548314398834518828c2),(2,p 0x44731431882c418820c2),(2,p 0x1e318a1c318818c2),(1,p 0x318c)] [])
theorem t216251_ok : checkTreeNode 11 72 14 [5,1,0,9,3,0,2,8,7,4] [13] [] t216251 = true := by
  decide +kernel
def t216250 : CertTree := (.dual 1 [(1,p 0x2108)] [])
theorem t216250_ok : checkTreeNode 11 72 14 [5,1,8,0,3,13,2,10,7,4] [] [] t216250 = true := by
  decide +kernel
def t216249 : CertTree := (.conflictDup 2 4 7 10)
theorem t216249_ok : checkTreeNode 11 72 14 [5,1,8,13,3,0,2,10,7,4] [] [] t216249 = true := by
  decide +kernel
def t216248 : CertTree := (.dual 30 [(1,p 0x54831478c41852082902),(2,p 0x44731468a41842082102),(2,p 0x3c63142908),(1,p 0x63182108)] [])
theorem t216248_ok : checkTreeNode 11 72 14 [5,1,8,0,3,0,2,10,7,4] [13] [] t216248 = true := by
  decide +kernel
def t199865 : CertTree := (.branch false t216261 [(4,t216262),(7,t216263)])
theorem t199865_ok : checkTreeNode 11 72 13 [6,1,10,9,0,3,2,0,8,4] [] [] t199865 = true := by
  dsimp only [t199865, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t216261_ok,t216262_ok,t216263_ok]
  decide +kernel
def t199864 : CertTree := (.branch false t216258 [(4,t216259),(7,t216260)])
theorem t199864_ok : checkTreeNode 11 72 13 [6,1,9,11,0,3,2,0,8,4] [] [] t199864 = true := by
  dsimp only [t199864, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t216258_ok,t216259_ok,t216260_ok]
  decide +kernel
def t199863 : CertTree := (.branch false t216255 [(2,t216256),(5,t216257)])
theorem t199863_ok : checkTreeNode 11 72 13 [6,1,0,8,3,0,2,10,5,4] [] [] t199863 = true := by
  dsimp only [t199863, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t216255_ok,t216256_ok,t216257_ok]
  decide +kernel
def t199862 : CertTree := (.advance 4 6 t216254)
theorem t199862_ok : checkTreeNode 11 72 13 [6,1,0,8,3,10,2,0,5,4] [] [] t199862 = true := by
  dsimp only [t199862, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t216254_ok]
  decide +kernel
def t199861 : CertTree := (.branch false t216251 [(2,t216252),(5,t216253)])
theorem t199861_ok : checkTreeNode 11 72 13 [5,1,0,9,3,0,2,8,7,4] [] [] t199861 = true := by
  dsimp only [t199861, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t216251_ok,t216252_ok,t216253_ok]
  decide +kernel
def t199860 : CertTree := (.branch false t216248 [(3,t216249),(5,t216250)])
theorem t199860_ok : checkTreeNode 11 72 13 [5,1,8,0,3,0,2,10,7,4] [] [] t199860 = true := by
  dsimp only [t199860, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t216248_ok,t216249_ok,t216250_ok]
  decide +kernel
def t199859 : CertTree := (.conflictDup 5 7 8 10)
theorem t199859_ok : checkTreeNode 11 72 13 [5,1,7,0,3,12,2,9,10,4] [] [] t199859 = true := by
  decide +kernel
def t199858 : CertTree := (.conflictDup 1 5 7 10)
theorem t199858_ok : checkTreeNode 11 72 13 [5,1,7,12,3,0,2,9,10,4] [] [] t199858 = true := by
  decide +kernel
def t199857 : CertTree := (.dual 30 [(1,p 0x54831478c41852082902),(2,p 0x44731468a41842082102),(2,p 0x3c63142908),(1,p 0x63182108)] [])
theorem t199857_ok : checkTreeNode 11 72 13 [5,1,7,0,3,0,2,9,10,4] [12] [] t199857 = true := by
  decide +kernel
def t172710 : CertTree := (.advance 8 10 t199865)
theorem t172710_ok : checkTreeNode 11 72 12 [6,1,10,9,0,3,2,0,8,4] [] [] t172710 = true := by
  dsimp only [t172710, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t199865_ok]
  decide +kernel
def t172709 : CertTree := (.conflictDup 0 3 5 8)
theorem t172709_ok : checkTreeNode 11 72 12 [6,1,9,0,0,3,2,11,8,4] [] [] t172709 = true := by
  decide +kernel
def t172708 : CertTree := (.conflictDup 0 3 4 7)
theorem t172708_ok : checkTreeNode 11 72 12 [6,1,9,0,11,3,2,0,8,4] [] [] t172708 = true := by
  decide +kernel
def t172707 : CertTree := (.advance 8 10 t199864)
theorem t172707_ok : checkTreeNode 11 72 12 [6,1,9,11,0,3,2,0,8,4] [] [] t172707 = true := by
  dsimp only [t172707, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t199864_ok]
  decide +kernel
def t172706 : CertTree := (.dual 30 [(1,p 0x2a520e29062278c41852082902),(2,p 0x2a520e21061e68a41842082102),(2,p 0x29081a2908),(1,p 0x162108)] [])
theorem t172706_ok : checkTreeNode 11 72 12 [6,1,9,0,0,3,2,0,8,4] [11] [] t172706 = true := by
  decide +kernel
def t172705 : CertTree := (.advance 6 8 t199863)
theorem t172705_ok : checkTreeNode 11 72 12 [6,1,0,8,3,0,2,10,5,4] [] [] t172705 = true := by
  dsimp only [t172705, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t199863_ok]
  decide +kernel
def t172704 : CertTree := (.advance 5 7 t199862)
theorem t172704_ok : checkTreeNode 11 72 12 [6,1,0,8,3,10,2,0,5,4] [] [] t172704 = true := by
  dsimp only [t172704, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t199862_ok]
  decide +kernel
def t172703 : CertTree := (.advance 3 5 t199861)
theorem t172703_ok : checkTreeNode 11 72 12 [5,1,0,9,3,0,2,8,7,4] [] [] t172703 = true := by
  dsimp only [t172703, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t199861_ok]
  decide +kernel
def t172702 : CertTree := (.advance 6 8 t199860)
theorem t172702_ok : checkTreeNode 11 72 12 [5,1,8,0,3,0,2,10,7,4] [] [] t172702 = true := by
  dsimp only [t172702, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t199860_ok]
  decide +kernel
def t172701 : CertTree := (.conflictDup 3 5 5 7)
theorem t172701_ok : checkTreeNode 11 72 12 [5,1,0,10,3,11,2,7,8,4] [] [] t172701 = true := by
  decide +kernel
def t172700 : CertTree := (.conflictDup 1 3 8 10)
theorem t172700_ok : checkTreeNode 11 72 12 [5,1,11,10,3,0,2,7,8,4] [] [] t172700 = true := by
  decide +kernel
def t172699 : CertTree := (.dual 30 [(1,p 0x548314398834518828c2),(2,p 0x44731431882c418820c2),(2,p 0x1e318a1c318818c2),(1,p 0x318c)] [])
theorem t172699_ok : checkTreeNode 11 72 12 [5,1,0,10,3,0,2,7,8,4] [11] [] t172699 = true := by
  decide +kernel
def t172698 : CertTree := (.branch false t199857 [(3,t199858),(5,t199859)])
theorem t172698_ok : checkTreeNode 11 72 12 [5,1,7,0,3,0,2,9,10,4] [] [] t172698 = true := by
  dsimp only [t172698, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t199857_ok,t199858_ok,t199859_ok]
  decide +kernel
def t137705 : CertTree := (.conflictDup 6 8 8 10)
theorem t137705_ok : checkTreeNode 11 72 11 [6,1,0,9,0,3,2,10,8,4] [] [] t137705 = true := by
  decide +kernel
def t137704 : CertTree := (.dual 20 [(1,p 0x15290714830941442083c718830c2),(1,p 0xa928389418420a24418820c2)] [])
theorem t137704_ok : checkTreeNode 11 72 11 [6,1,0,9,10,3,2,0,8,4] [] [] t137704 = true := by
  decide +kernel
def t137703 : CertTree := (.advance 1 3 t172710)
theorem t137703_ok : checkTreeNode 11 72 11 [6,1,10,9,0,3,2,0,8,4] [] [] t137703 = true := by
  dsimp only [t137703, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t172710_ok]
  decide +kernel
def t137702 : CertTree := (.dual 30 [(1,p 0x2a520e290622394834518828c2),(2,p 0x2a520e21061e31482c418820c2),(2,p 0x29081a29481c318818c2),(1,p 0x294a)] [])
theorem t137702_ok : checkTreeNode 11 72 11 [6,1,0,9,0,3,2,0,8,4] [10] [] t137702 = true := by
  decide +kernel
def t137701 : CertTree := (.branch false t172706 [(3,t172707),(4,t172708),(7,t172709)])
theorem t137701_ok : checkTreeNode 11 72 11 [6,1,9,0,0,3,2,0,8,4] [] [] t137701 = true := by
  dsimp only [t137701, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t172706_ok,t172707_ok,t172708_ok,t172709_ok]
  decide +kernel
def t137700 : CertTree := (.advance 3 5 t172705)
theorem t137700_ok : checkTreeNode 11 72 11 [6,1,0,8,3,0,2,10,5,4] [] [] t137700 = true := by
  dsimp only [t137700, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t172705_ok]
  decide +kernel
def t137699 : CertTree := (.advance 3 5 t172704)
theorem t137699_ok : checkTreeNode 11 72 11 [6,1,0,8,3,10,2,0,5,4] [] [] t137699 = true := by
  dsimp only [t137699, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t172704_ok]
  decide +kernel
def t137698 : CertTree := (.conflictDup 1 3 3 5)
theorem t137698_ok : checkTreeNode 11 72 11 [6,1,10,8,3,0,2,0,5,4] [] [] t137698 = true := by
  decide +kernel
def t137697 : CertTree := (.dual 30 [(1,p 0x2a520e548314398834518828c2),(2,p 0x2a520e44731431882c418820c2),(2,p 0x29081e318a1c318818c2),(1,p 0x318c)] [])
theorem t137697_ok : checkTreeNode 11 72 11 [6,1,0,8,3,0,2,0,5,4] [10] [] t137697 = true := by
  decide +kernel
def t137696 : CertTree := (.advance 8 10 t172703)
theorem t137696_ok : checkTreeNode 11 72 11 [5,1,0,9,3,0,2,8,7,4] [] [] t137696 = true := by
  dsimp only [t137696, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t172703_ok]
  decide +kernel
def t137695 : CertTree := (.advance 8 10 t172702)
theorem t137695_ok : checkTreeNode 11 72 11 [5,1,8,0,3,0,2,10,7,4] [] [] t137695 = true := by
  dsimp only [t137695, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t172702_ok]
  decide +kernel
def t137694 : CertTree := (.dual 2 [(1,p 0x84202908),(1,p 0x4210)] [])
theorem t137694_ok : checkTreeNode 11 72 11 [5,1,8,0,3,10,2,0,7,4] [] [] t137694 = true := by
  decide +kernel
def t137693 : CertTree := (.dual 7 [(1,p 0x2a520e4473143988)] [])
theorem t137693_ok : checkTreeNode 11 72 11 [5,1,8,10,3,0,2,0,7,4] [] [] t137693 = true := by
  decide +kernel
def t137692 : CertTree := (.dual 30 [(1,p 0x2a520e54831478c41852082902),(2,p 0x2a520e44731468a41842082102),(2,p 0x52103c63142908),(1,p 0x63182108)] [])
theorem t137692_ok : checkTreeNode 11 72 11 [5,1,8,0,3,0,2,0,7,4] [10] [] t137692 = true := by
  decide +kernel
def t137691 : CertTree := (.conflictDup 5 7 8 10)
theorem t137691_ok : checkTreeNode 11 72 11 [5,1,0,0,3,10,2,7,8,4] [] [] t137691 = true := by
  decide +kernel
def t137690 : CertTree := (.branch false t172699 [(2,t172700),(5,t172701)])
theorem t137690_ok : checkTreeNode 11 72 11 [5,1,0,10,3,0,2,7,8,4] [] [] t137690 = true := by
  dsimp only [t137690, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t172699_ok,t172700_ok,t172701_ok]
  decide +kernel
def t137689 : CertTree := (.dual 6 [(1,p 0x22418a2c520c2904)] [])
theorem t137689_ok : checkTreeNode 11 72 11 [5,1,10,0,3,0,2,7,8,4] [] [] t137689 = true := by
  decide +kernel
def t137688 : CertTree := (.dual 30 [(1,p 0xa90628f34518828c2),(2,p 0x88e628d2c418820c2),(2,p 0x78c628b1c318818c2),(1,p 0x63182108)] [])
theorem t137688_ok : checkTreeNode 11 72 11 [5,1,0,0,3,0,2,7,8,4] [10] [] t137688 = true := by
  decide +kernel
def t137687 : CertTree := (.advance 6 8 t172698)
theorem t137687_ok : checkTreeNode 11 72 11 [5,1,7,0,3,0,2,9,10,4] [] [] t137687 = true := by
  dsimp only [t137687, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t172698_ok]
  decide +kernel
def t137686 : CertTree := (.conflictDup 0 3 4 6)
theorem t137686_ok : checkTreeNode 11 72 11 [5,1,7,0,3,10,2,9,0,4] [] [] t137686 = true := by
  decide +kernel
def t137685 : CertTree := (.conflictDup 0 3 3 5)
theorem t137685_ok : checkTreeNode 11 72 11 [5,1,7,10,3,0,2,9,0,4] [] [] t137685 = true := by
  decide +kernel
def t137684 : CertTree := (.dual 30 [(1,p 0x54a4a0524e54831478c41852082902),(2,p 0x54a4a0524e44731468a41842082102),(2,p 0x2a52503c63142908),(1,p 0x1494863182108)] [])
theorem t137684_ok : checkTreeNode 11 72 11 [5,1,7,0,3,0,2,9,0,4] [10] [] t137684 = true := by
  decide +kernel
def t98889 : CertTree := (.dual 30 [(1,p 0x44f34518828c2),(2,p 0x3cd2c418820c2),(2,p 0x34b1c318818c2),(1,p 0x162108)] [])
theorem t98889_ok : checkTreeNode 11 72 10 [6,1,0,0,0,3,2,9,8,4] [] [] t98889 = true := by
  decide +kernel
def t98888 : CertTree := (.conflictDup 4 6 8 10)
theorem t98888_ok : checkTreeNode 11 72 10 [6,1,0,0,9,3,2,0,8,4] [] [] t98888 = true := by
  decide +kernel
def t98887 : CertTree := (.branch false t137702 [(2,t137703),(4,t137704),(7,t137705)])
theorem t98887_ok : checkTreeNode 11 72 10 [6,1,0,9,0,3,2,0,8,4] [] [] t98887 = true := by
  dsimp only [t98887, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t137702_ok,t137703_ok,t137704_ok,t137705_ok]
  decide +kernel
def t98886 : CertTree := (.advance 1 3 t137701)
theorem t98886_ok : checkTreeNode 11 72 10 [6,1,9,0,0,3,2,0,8,4] [] [] t98886 = true := by
  dsimp only [t98886, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t137701_ok]
  decide +kernel
def t98885 : CertTree := (.dual 30 [(1,p 0x54a41c520c44f34518828c2),(2,p 0x54a41c420c3cd2c418820c2),(2,p 0x521034b1c318818c2),(1,p 0x162108)] [])
theorem t98885_ok : checkTreeNode 11 72 10 [6,1,0,0,0,3,2,0,8,4] [9] [] t98885 = true := by
  decide +kernel
def t98884 : CertTree := (.branch false t137697 [(2,t137698),(5,t137699),(7,t137700)])
theorem t98884_ok : checkTreeNode 11 72 10 [6,1,0,8,3,0,2,0,5,4] [] [] t98884 = true := by
  dsimp only [t98884, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t137697_ok,t137698_ok,t137699_ok,t137700_ok]
  decide +kernel
def t98883 : CertTree := (.conflictDup 5 7 8 10)
theorem t98883_ok : checkTreeNode 11 72 10 [5,1,0,0,3,9,2,8,7,4] [] [] t98883 = true := by
  decide +kernel
def t98882 : CertTree := (.advance 6 8 t137696)
theorem t98882_ok : checkTreeNode 11 72 10 [5,1,0,9,3,0,2,8,7,4] [] [] t98882 = true := by
  dsimp only [t98882, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t137696_ok]
  decide +kernel
def t98881 : CertTree := (.conflictDup 0 3 7 9)
theorem t98881_ok : checkTreeNode 11 72 10 [5,1,9,0,3,0,2,8,7,4] [] [] t98881 = true := by
  decide +kernel
def t98880 : CertTree := (.dual 30 [(1,p 0xa90628f34518828c2),(2,p 0x88e628d2c418820c2),(2,p 0x78c628b1c318818c2),(1,p 0x63182108)] [])
theorem t98880_ok : checkTreeNode 11 72 10 [5,1,0,0,3,0,2,8,7,4] [9] [] t98880 = true := by
  decide +kernel
def t98879 : CertTree := (.branch false t137692 [(3,t137693),(5,t137694),(7,t137695)])
theorem t98879_ok : checkTreeNode 11 72 10 [5,1,8,0,3,0,2,0,7,4] [] [] t98879 = true := by
  dsimp only [t98879, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t137692_ok,t137693_ok,t137694_ok,t137695_ok]
  decide +kernel
def t98878 : CertTree := (.branch false t137688 [(2,t137689),(3,t137690),(5,t137691)])
theorem t98878_ok : checkTreeNode 11 72 10 [5,1,0,0,3,0,2,7,8,4] [] [] t98878 = true := by
  dsimp only [t98878, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t137688_ok,t137689_ok,t137690_ok,t137691_ok]
  decide +kernel
def t98877 : CertTree := (.conflictDup 0 3 8 10)
theorem t98877_ok : checkTreeNode 11 72 10 [5,1,7,0,3,0,2,0,9,4] [] [] t98877 = true := by
  decide +kernel
def t98876 : CertTree := (.branch false t137684 [(3,t137685),(5,t137686),(8,t137687)])
theorem t98876_ok : checkTreeNode 11 72 10 [5,1,7,0,3,0,2,9,0,4] [] [] t98876 = true := by
  dsimp only [t98876, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t137684_ok,t137685_ok,t137686_ok,t137687_ok]
  decide +kernel
def t98875 : CertTree := (.dual 8 [(1,p 0x1544841c58841842082102),(3,p 0x1544841c2108)] [])
theorem t98875_ok : checkTreeNode 11 72 10 [5,1,7,0,3,9,2,0,0,4] [] [] t98875 = true := by
  decide +kernel
def t98874 : CertTree := (.dual 10001 [(833,p 0xaaa520e4473143988),(834,p 0xaaa4a0e3c73143188)] [])
theorem t98874_ok : checkTreeNode 11 72 10 [5,1,7,9,3,0,2,0,0,4] [] [] t98874 = true := by
  decide +kernel
def t98873 : CertTree := (.dual 30 [(1,p 0xaaa520e54831478c41852082902),(2,p 0xaaa520e44731468a41842082102),(2,p 0x2a52103c63142908),(1,p 0x1494863182108)] [])
theorem t98873_ok : checkTreeNode 11 72 10 [5,1,7,0,3,0,2,0,0,4] [9] [] t98873 = true := by
  decide +kernel
def t98872 : CertTree := (.dual 30 [(1,p 0xf34518828c2),(2,p 0xd2c418820c2),(2,p 0xb1c318818c2),(1,p 0x2108)] [])
theorem t98872_ok : checkTreeNode 11 72 10 [4,1,0,0,3,9,2,8,7,6] [] [] t98872 = true := by
  decide +kernel
def t98871 : CertTree := (.dual 9 [(1,p 0x4c831439882c518828c2)] [])
theorem t98871_ok : checkTreeNode 11 72 10 [4,1,0,9,3,0,2,8,7,6] [] [] t98871 = true := by
  decide +kernel
def t98870 : CertTree := (.conflictDup 1 3 6 8)
theorem t98870_ok : checkTreeNode 11 72 10 [4,1,9,0,3,0,2,8,7,6] [] [] t98870 = true := by
  decide +kernel
def t98869 : CertTree := (.dual 30 [(1,p 0xa90628f34518828c2),(2,p 0x88e628d2c418820c2),(2,p 0x78c628b1c318818c2),(1,p 0x63182108)] [])
theorem t98869_ok : checkTreeNode 11 72 10 [4,1,0,0,3,0,2,8,7,6] [9] [] t98869 = true := by
  decide +kernel
def t60832 : CertTree := (.branch false t98885 [(2,t98886),(3,t98887),(4,t98888),(7,t98889)])
theorem t60832_ok : checkTreeNode 11 72 9 [6,1,0,0,0,3,2,0,8,4] [] [] t60832 = true := by
  dsimp only [t60832, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t98885_ok,t98886_ok,t98887_ok,t98888_ok,t98889_ok]
  decide +kernel
def t60831 : CertTree := (.dual 9999 [(1111,p 0xa94940949c4a4c44f24418820c2),(370,p 0xa94940949c4a4c3cb24418820c2),(371,p 0x2a4a503491c318818c2)] [])
theorem t60831_ok : checkTreeNode 11 72 9 [6,1,0,0,0,3,2,8,0,4] [] [] t60831 = true := by
  decide +kernel
def t60830 : CertTree := (.dual 17 [(1,p 0xaaa520e29061482913c718830c2),(1,p 0x55321071083091c318818c2)] [])
theorem t60830_ok : checkTreeNode 11 72 9 [6,1,0,0,8,3,2,0,0,4] [] [] t60830 = true := by
  decide +kernel
def t60829 : CertTree := (.dual 10001 [(263,p 0xaaa520e29062239483c718828c2),(1053,p 0xaaa4a0e25061e394824418820c2),(131,p 0x25290e18c4)] [])
theorem t60829_ok : checkTreeNode 11 72 9 [6,1,0,8,0,3,2,0,0,4] [] [] t60829 = true := by
  decide +kernel
def t60828 : CertTree := (.dual 10001 [(1429,p 0x551210710830f2c420c2104),(2857,p 0x5512107162108),(1428,p 0x2529162108)] [])
theorem t60828_ok : checkTreeNode 11 72 9 [6,1,8,0,0,3,2,0,0,4] [] [] t60828 = true := by
  decide +kernel
def t60827 : CertTree := (.dual 30 [(1,p 0x1554a41c520c44f34518828c2),(2,p 0x1554a41c420c3cd2c418820c2),(2,p 0x2a521034b1c318818c2),(1,p 0x2929162108)] [])
theorem t60827_ok : checkTreeNode 11 72 9 [6,1,0,0,0,3,2,0,0,4] [8] [] t60827 = true := by
  decide +kernel
def t60826 : CertTree := (.dual 3 [(1,p 0x78c628b1c318818c2)] [])
theorem t60826_ok : checkTreeNode 11 72 9 [6,1,0,0,3,0,2,8,5,4] [] [] t60826 = true := by
  decide +kernel
def t60825 : CertTree := (.dual 2 [(1,p 0x44841c58e18c4)] [])
theorem t60825_ok : checkTreeNode 11 72 9 [6,1,0,0,3,8,2,0,5,4] [] [] t60825 = true := by
  decide +kernel
def t60824 : CertTree := (.advance 8 10 t98884)
theorem t60824_ok : checkTreeNode 11 72 9 [6,1,0,8,3,0,2,0,5,4] [] [] t60824 = true := by
  dsimp only [t60824, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t98884_ok]
  decide +kernel
def t60823 : CertTree := (.conflictDup 1 3 8 10)
theorem t60823_ok : checkTreeNode 11 72 9 [6,1,8,0,3,0,2,0,5,4] [] [] t60823 = true := by
  decide +kernel
def t60822 : CertTree := (.dual 30 [(1,p 0x54a41ca90628f34518828c2),(2,p 0x54a41c88e628d2c418820c2),(2,p 0xa42078c628b1c318818c2),(1,p 0x63182108)] [])
theorem t60822_ok : checkTreeNode 11 72 9 [6,1,0,0,3,0,2,0,5,4] [8] [] t60822 = true := by
  decide +kernel
def t60821 : CertTree := (.branch false t98880 [(2,t98881),(3,t98882),(5,t98883)])
theorem t60821_ok : checkTreeNode 11 72 9 [5,1,0,0,3,0,2,8,7,4] [] [] t60821 = true := by
  dsimp only [t60821, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t98880_ok,t98881_ok,t98882_ok,t98883_ok]
  decide +kernel
def t60820 : CertTree := (.conflictDup 4 6 8 10)
theorem t60820_ok : checkTreeNode 11 72 9 [5,1,0,0,3,8,2,0,7,4] [] [] t60820 = true := by
  decide +kernel
def t60819 : CertTree := (.conflictDup 3 5 8 10)
theorem t60819_ok : checkTreeNode 11 72 9 [5,1,0,8,3,0,2,0,7,4] [] [] t60819 = true := by
  decide +kernel
def t60818 : CertTree := (.advance 1 3 t98879)
theorem t60818_ok : checkTreeNode 11 72 9 [5,1,8,0,3,0,2,0,7,4] [] [] t60818 = true := by
  dsimp only [t60818, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t98879_ok]
  decide +kernel
def t60817 : CertTree := (.dual 30 [(1,p 0x54a41ca90628f34518828c2),(2,p 0x54a41c88e628d2c418820c2),(2,p 0xa42078c628b1c318818c2),(1,p 0x63182108)] [])
theorem t60817_ok : checkTreeNode 11 72 9 [5,1,0,0,3,0,2,0,7,4] [8] [] t60817 = true := by
  decide +kernel
def t60816 : CertTree := (.advance 6 8 t98878)
theorem t60816_ok : checkTreeNode 11 72 9 [5,1,0,0,3,0,2,7,8,4] [] [] t60816 = true := by
  dsimp only [t60816, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t98878_ok]
  decide +kernel
def t60815 : CertTree := (.dual 30 [(1,p 0x2a5250292714930f34518828c2),(2,p 0x15292814938d2c418820c2),(2,p 0xa94940b1c318818c2),(1,p 0xa4a42108)] [])
theorem t60815_ok : checkTreeNode 11 72 9 [5,1,0,0,3,8,2,7,0,4] [] [] t60815 = true := by
  decide +kernel
def t60814 : CertTree := (.dual 10000 [(278,p 0x54a4a0524e54931441882c518828c2),(833,p 0x54a4a0524e44831439882c518828c2),(2500,p 0x4a52)] [])
theorem t60814_ok : checkTreeNode 11 72 9 [5,1,0,8,3,0,2,7,0,4] [] [] t60814 = true := by
  decide +kernel
def t60813 : CertTree := (.conflictDup 1 3 6 8)
theorem t60813_ok : checkTreeNode 11 72 9 [5,1,8,0,3,0,2,7,0,4] [] [] t60813 = true := by
  decide +kernel
def t60812 : CertTree := (.dual 30 [(1,p 0xa94940a49ca90628f34518828c2),(2,p 0xa94940a49c88e628d2c418820c2),(2,p 0x54a4a078c628b1c318818c2),(1,p 0x1494863182108)] [])
theorem t60812_ok : checkTreeNode 11 72 9 [5,1,0,0,3,0,2,7,0,4] [8] [] t60812 = true := by
  decide +kernel
def t60811 : CertTree := (.branch false t98873 [(3,t98874),(5,t98875),(7,t98876),(8,t98877)])
theorem t60811_ok : checkTreeNode 11 72 9 [5,1,7,0,3,0,2,0,0,4] [] [] t60811 = true := by
  dsimp only [t60811, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t98873_ok,t98874_ok,t98875_ok,t98876_ok,t98877_ok]
  decide +kernel
def t60810 : CertTree := (.dual 2 [(1,p 0x34631458e18c4)] [])
theorem t60810_ok : checkTreeNode 11 72 9 [6,1,0,0,3,0,2,8,4,5] [] [] t60810 = true := by
  decide +kernel
def t60809 : CertTree := (.dual 2 [(1,p 0x44841c58e18c4)] [])
theorem t60809_ok : checkTreeNode 11 72 9 [6,1,0,0,3,8,2,0,4,5] [] [] t60809 = true := by
  decide +kernel
def t60808 : CertTree := (.dual 9 [(1,p 0x2a520e4c831439882c518828c2)] [])
theorem t60808_ok : checkTreeNode 11 72 9 [6,1,0,8,3,0,2,0,4,5] [] [] t60808 = true := by
  decide +kernel
def t60807 : CertTree := (.conflictDup 1 3 8 10)
theorem t60807_ok : checkTreeNode 11 72 9 [6,1,8,0,3,0,2,0,4,5] [] [] t60807 = true := by
  decide +kernel
def t60806 : CertTree := (.dual 30 [(1,p 0x54a41ca90628f34518828c2),(2,p 0x54a41c88e628d2c418820c2),(2,p 0xa42078c628b1c318818c2),(1,p 0x63182108)] [])
theorem t60806_ok : checkTreeNode 11 72 9 [6,1,0,0,3,0,2,0,4,5] [8] [] t60806 = true := by
  decide +kernel
def t60805 : CertTree := (.branch false t98869 [(2,t98870),(3,t98871),(5,t98872)])
theorem t60805_ok : checkTreeNode 11 72 9 [4,1,0,0,3,0,2,8,7,6] [] [] t60805 = true := by
  dsimp only [t60805, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t98869_ok,t98870_ok,t98871_ok,t98872_ok]
  decide +kernel
def t60804 : CertTree := (.conflictDup 4 7 8 10)
theorem t60804_ok : checkTreeNode 11 72 9 [4,1,0,0,3,8,2,0,7,6] [] [] t60804 = true := by
  decide +kernel
def t60803 : CertTree := (.dual 9 [(1,p 0x2a520e4c831439882c518828c2)] [])
theorem t60803_ok : checkTreeNode 11 72 9 [4,1,0,8,3,0,2,0,7,6] [] [] t60803 = true := by
  decide +kernel
def t60802 : CertTree := (.conflictDup 0 3 8 10)
theorem t60802_ok : checkTreeNode 11 72 9 [4,1,8,0,3,0,2,0,7,6] [] [] t60802 = true := by
  decide +kernel
def t60801 : CertTree := (.dual 30 [(1,p 0x54a41ca90628f34518828c2),(2,p 0x54a41c88e628d2c418820c2),(2,p 0xa42078c628b1c318818c2),(1,p 0x63182108)] [])
theorem t60801_ok : checkTreeNode 11 72 9 [4,1,0,0,3,0,2,0,7,6] [8] [] t60801 = true := by
  decide +kernel
def t31043 : CertTree := (.branch false t60827 [(2,t60828),(3,t60829),(4,t60830),(7,t60831),(8,t60832)])
theorem t31043_ok : checkTreeNode 11 72 8 [6,1,0,0,0,3,2,0,0,4] [] [] t31043 = true := by
  dsimp only [t31043, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t60827_ok,t60828_ok,t60829_ok,t60830_ok,t60831_ok,t60832_ok]
  decide +kernel
def t31042 : CertTree := (.branch false t60822 [(2,t60823),(3,t60824),(5,t60825),(7,t60826)])
theorem t31042_ok : checkTreeNode 11 72 8 [6,1,0,0,3,0,2,0,5,4] [] [] t31042 = true := by
  dsimp only [t31042, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t60822_ok,t60823_ok,t60824_ok,t60825_ok,t60826_ok]
  decide +kernel
def t31041 : CertTree := (.branch false t60817 [(2,t60818),(3,t60819),(5,t60820),(7,t60821)])
theorem t31041_ok : checkTreeNode 11 72 8 [5,1,0,0,3,0,2,0,7,4] [] [] t31041 = true := by
  dsimp only [t31041, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t60817_ok,t60818_ok,t60819_ok,t60820_ok,t60821_ok]
  decide +kernel
def t31040 : CertTree := (.branch false t60812 [(2,t60813),(3,t60814),(5,t60815),(8,t60816)])
theorem t31040_ok : checkTreeNode 11 72 8 [5,1,0,0,3,0,2,7,0,4] [] [] t31040 = true := by
  dsimp only [t31040, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t60812_ok,t60813_ok,t60814_ok,t60815_ok,t60816_ok]
  decide +kernel
def t31039 : CertTree := (.dual 40 [(2,p 0xaaa520e29061482913c718828c2),(7,p 0x1544841c48e18c4),(3,p 0xa4a42108)] [])
theorem t31039_ok : checkTreeNode 11 72 8 [5,1,0,0,3,7,2,0,0,4] [] [] t31039 = true := by
  decide +kernel
def t31038 : CertTree := (.dual 9 [(1,p 0xaaa520e4c831439882c518828c2)] [])
theorem t31038_ok : checkTreeNode 11 72 8 [5,1,0,7,3,0,2,0,0,4] [] [] t31038 = true := by
  decide +kernel
def t31037 : CertTree := (.advance 1 3 t60811)
theorem t31037_ok : checkTreeNode 11 72 8 [5,1,7,0,3,0,2,0,0,4] [] [] t31037 = true := by
  dsimp only [t31037, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t60811_ok]
  decide +kernel
def t31036 : CertTree := (.dual 30 [(1,p 0x1554a41ca90628f34518828c2),(2,p 0x1554a41c88e628d2c418820c2),(2,p 0x54a42078c628b1c318818c2),(1,p 0x1494863182108)] [])
theorem t31036_ok : checkTreeNode 11 72 8 [5,1,0,0,3,0,2,0,0,4] [7] [] t31036 = true := by
  decide +kernel
def t31035 : CertTree := (.branch false t60806 [(2,t60807),(3,t60808),(5,t60809),(7,t60810)])
theorem t31035_ok : checkTreeNode 11 72 8 [6,1,0,0,3,0,2,0,4,5] [] [] t31035 = true := by
  dsimp only [t31035, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t60806_ok,t60807_ok,t60808_ok,t60809_ok,t60810_ok]
  decide +kernel
def t31034 : CertTree := (.branch false t60801 [(2,t60802),(3,t60803),(5,t60804),(7,t60805)])
theorem t31034_ok : checkTreeNode 11 72 8 [4,1,0,0,3,0,2,0,7,6] [] [] t31034 = true := by
  dsimp only [t31034, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t60801_ok,t60802_ok,t60803_ok,t60804_ok,t60805_ok]
  decide +kernel
def t31033 : CertTree := (.dual 10001 [(714,p 0xa94940a49c990628f2c518828c2),(715,p 0xa94940a49c88e628b24418818c2)] [])
theorem t31033_ok : checkTreeNode 11 72 8 [4,1,0,0,3,0,2,7,0,6] [] [] t31033 = true := by
  decide +kernel
def t31032 : CertTree := (.dual 10004 [(385,p 0xaaa520e29061482913c718830c2),(1153,p 0x553210710830d1c318818c2),(385,p 0xa9084091c318818c2),(1923,p 0x4a52)] [])
theorem t31032_ok : checkTreeNode 11 72 8 [4,1,0,0,3,7,2,0,0,6] [] [] t31032 = true := by
  decide +kernel
def t31031 : CertTree := (.dual 9 [(1,p 0xaaa520e4c831439882c518828c2)] [])
theorem t31031_ok : checkTreeNode 11 72 8 [4,1,0,7,3,0,2,0,0,6] [] [] t31031 = true := by
  decide +kernel
def t31030 : CertTree := (.dual 10003 [(577,p 0xaaa520e44831478a41852082902),(385,p 0xaaa520e44831458a41852082102),(769,p 0xaa6420e3c73142908),(1923,p 0x4a52)] [])
theorem t31030_ok : checkTreeNode 11 72 8 [4,1,7,0,3,0,2,0,0,6] [] [] t31030 = true := by
  decide +kernel
def t31029 : CertTree := (.dual 30 [(1,p 0x1554a41ca90628f34518828c2),(2,p 0x1554a41c88e628d2c418820c2),(2,p 0x54a42078c628b1c318818c2),(1,p 0x1494863182108)] [])
theorem t31029_ok : checkTreeNode 11 72 8 [4,1,0,0,3,0,2,0,0,6] [7] [] t31029 = true := by
  decide +kernel
def t12968 : CertTree := (.dual 9998 [(476,p 0xa94838a418a9e78e3109),(476,p 0xa94838a41879e4883109),(477,p 0x123863105),(238,p 0x3863105)] [])
theorem t12968_ok : checkTreeNode 11 72 7 [0,1,0,0,0,3,2,0,6,4] [] [] t12968 = true := by
  decide +kernel
def t12967 : CertTree := (.dual 30 [(1,p 0x15292814938a49889e68a310b),(2,p 0xa94940a49c79a5883109),(2,p 0x54a4a06963863107),(1,p 0xa4a45884205),(9,p 0x3)] [])
theorem t12967_ok : checkTreeNode 11 72 7 [0,1,0,0,0,3,2,6,0,4] [] [] t12967 = true := by
  decide +kernel
def t12966 : CertTree := (.dual 10002 [(565,p 0x1554a41c520c29051e78e310b),(218,p 0x1554a41c520c21051e4883107),(521,p 0x5512107123863107),(261,p 0x2929084205),(522,p 0x149485)] [])
theorem t12966_ok : checkTreeNode 11 72 7 [0,1,0,0,6,3,2,0,0,4] [] [] t12966 = true := by
  decide +kernel
def t12965 : CertTree := (.dual 9999 [(667,p 0x1554a41c4a0c3c729058a3109),(666,p 0x1554a41c420c3c72905883109),(1334,p 0x129483),(3333,p 0x3)] [])
theorem t12965_ok : checkTreeNode 11 72 7 [0,1,0,6,0,3,2,0,0,4] [] [] t12965 = true := by
  decide +kernel
def t12964 : CertTree := (.dual 25 [(2,p 0x1554a41c520c44f18830c4109),(1,p 0x1554841c420c3c91083084107),(5,p 0x129485)] [])
theorem t12964_ok : checkTreeNode 11 72 7 [0,1,6,0,0,3,2,0,0,4] [] [] t12964 = true := by
  decide +kernel
def t12963 : CertTree := (.advance 0 2 t31043)
theorem t12963_ok : checkTreeNode 11 72 7 [6,1,0,0,0,3,2,0,0,4] [] [] t12963 = true := by
  dsimp only [t12963, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t31043_ok]
  decide +kernel
def t12962 : CertTree := (.dual 30 [(1,p 0x2aa94838a41889e68a310b),(2,p 0x2aa94838841879a5883109),(2,p 0x54a4206963863107),(1,p 0xa4a45884205),(9,p 0x3)] [])
theorem t12962_ok : checkTreeNode 11 72 7 [0,1,0,0,0,3,2,0,0,4] [6] [] t12962 = true := by
  decide +kernel
def t12961 : CertTree := (.dual 30 [(1,p 0x1520c51e68a310b),(2,p 0x111cc51a5883109),(2,p 0xf18c5163863107),(1,p 0x18c6084205),(9,p 0x3)] [])
theorem t12961_ok : checkTreeNode 11 72 7 [0,1,0,0,3,0,2,6,5,4] [] [] t12961 = true := by
  decide +kernel
def t12960 : CertTree := (.conflictDup 4 6 8 10)
theorem t12960_ok : checkTreeNode 11 72 7 [0,1,0,0,3,6,2,0,5,4] [] [] t12960 = true := by
  decide +kernel
def t12959 : CertTree := (.conflictDup 3 5 8 10)
theorem t12959_ok : checkTreeNode 11 72 7 [0,1,0,6,3,0,2,0,5,4] [] [] t12959 = true := by
  decide +kernel
def t12958 : CertTree := (.dual 10001 [(86,p 0x54a41ca94628f1c830e410b),(173,p 0x54a41c88e628b14830a4107),(1293,p 0x54a41c78e628b14830a4107),(2586,p 0xc6305)] [])
theorem t12958_ok : checkTreeNode 11 72 7 [0,1,6,0,3,0,2,0,5,4] [] [] t12958 = true := by
  decide +kernel
def t12957 : CertTree := (.advance 0 2 t31042)
theorem t12957_ok : checkTreeNode 11 72 7 [6,1,0,0,3,0,2,0,5,4] [] [] t12957 = true := by
  dsimp only [t12957, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t31042_ok]
  decide +kernel
def t12956 : CertTree := (.dual 30 [(1,p 0xa94839520c51e68a310b),(2,p 0xa9483911cc51a5883109),(2,p 0x14840f18c5163863107),(1,p 0x18c6084205),(9,p 0x3)] [])
theorem t12956_ok : checkTreeNode 11 72 7 [0,1,0,0,3,0,2,0,5,4] [6] [] t12956 = true := by
  decide +kernel
def t12955 : CertTree := (.branch false t31036 [(2,t31037),(3,t31038),(5,t31039),(7,t31040),(8,t31041)])
theorem t12955_ok : checkTreeNode 11 72 7 [5,1,0,0,3,0,2,0,0,4] [] [] t12955 = true := by
  dsimp only [t12955, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t31036_ok,t31037_ok,t31038_ok,t31039_ok,t31040_ok,t31041_ok]
  decide +kernel
def t12954 : CertTree := (.dual 30 [(1,p 0x1520c51e68a310b),(2,p 0x111cc51a5883109),(2,p 0xf18c5163863107),(1,p 0x18c6084205),(9,p 0x3)] [])
theorem t12954_ok : checkTreeNode 11 72 7 [0,1,0,0,3,0,2,6,4,5] [] [] t12954 = true := by
  decide +kernel
def t12953 : CertTree := (.conflictDup 4 6 8 10)
theorem t12953_ok : checkTreeNode 11 72 7 [0,1,0,0,3,6,2,0,4,5] [] [] t12953 = true := by
  decide +kernel
def t12952 : CertTree := (.conflictDup 3 5 8 10)
theorem t12952_ok : checkTreeNode 11 72 7 [0,1,0,6,3,0,2,0,4,5] [] [] t12952 = true := by
  decide +kernel
def t12951 : CertTree := (.dual 10001 [(86,p 0x54a41ca94628f1c830e410b),(173,p 0x54a41c88e628b14830a4107),(1293,p 0x54a41c78e628b14830a4107),(2586,p 0xc6305)] [])
theorem t12951_ok : checkTreeNode 11 72 7 [0,1,6,0,3,0,2,0,4,5] [] [] t12951 = true := by
  decide +kernel
def t12950 : CertTree := (.advance 0 2 t31035)
theorem t12950_ok : checkTreeNode 11 72 7 [6,1,0,0,3,0,2,0,4,5] [] [] t12950 = true := by
  dsimp only [t12950, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t31035_ok]
  decide +kernel
def t12949 : CertTree := (.dual 30 [(1,p 0xa94839520c51e68a310b),(2,p 0xa9483911cc51a5883109),(2,p 0x14840f18c5163863107),(1,p 0x18c6084205),(9,p 0x3)] [])
theorem t12949_ok : checkTreeNode 11 72 7 [0,1,0,0,3,0,2,0,4,5] [6] [] t12949 = true := by
  decide +kernel
def t12948 : CertTree := (.branch false t31029 [(2,t31030),(3,t31031),(5,t31032),(7,t31033),(8,t31034)])
theorem t12948_ok : checkTreeNode 11 72 7 [4,1,0,0,3,0,2,0,0,6] [] [] t12948 = true := by
  dsimp only [t12948, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t31029_ok,t31030_ok,t31031_ok,t31032_ok,t31033_ok,t31034_ok]
  decide +kernel
def t12947 : CertTree := (.dual 10001 [(909,p 0x2a529254a41c990628f2c518828c2),(455,p 0x2a52924c941c78e628b1c318818c2),(227,p 0x294a0e18c4)] [])
theorem t12947_ok : checkTreeNode 11 72 7 [4,1,0,0,3,0,2,0,6,0] [] [] t12947 = true := by
  decide +kernel
def t12946 : CertTree := (.dual 10002 [(714,p 0x2aa94940a49c990628f2c518828c2),(715,p 0x2aa94940a49c88e628b24418818c2),(714,p 0x2a4a52)] [])
theorem t12946_ok : checkTreeNode 11 72 7 [4,1,0,0,3,0,2,6,0,0] [] [] t12946 = true := by
  decide +kernel
def t12945 : CertTree := (.dual 9999 [(154,p 0x2aaaa520e29061482913c718838c2),(615,p 0x2aaaa520e250612828f2c518820c2),(923,p 0xaaa890838b1c318818c2),(1693,p 0x2a4a52)] [])
theorem t12945_ok : checkTreeNode 11 72 7 [4,1,0,0,3,6,2,0,0,0] [] [] t12945 = true := by
  decide +kernel
def t12944 : CertTree := (.dual 10001 [(556,p 0x2aaaa520e4c931441882c518828c2),(555,p 0x2aaaa520e44731439882c518828c2),(2222,p 0x2a4a52)] [])
theorem t12944_ok : checkTreeNode 11 72 7 [4,1,0,6,3,0,2,0,0,0] [] [] t12944 = true := by
  decide +kernel
def t12943 : CertTree := (.dual 10000 [(1111,p 0x2aaaa520e4c831468a41852082902),(556,p 0x5494a4398c),(5000,p 0x5294)] [])
theorem t12943_ok : checkTreeNode 11 72 7 [4,1,6,0,3,0,2,0,0,0] [] [] t12943 = true := by
  decide +kernel
def t12942 : CertTree := (.dual 30 [(1,p 0x55554a41ca90628f34518828c2),(2,p 0x55554a41c88e628d2c418820c2),(2,p 0x1554a42078c628b1c318818c2),(1,p 0xa9494863182108),(9,p 0x5294)] [])
theorem t12942_ok : checkTreeNode 11 72 7 [4,1,0,0,3,0,2,0,0,0] [6] [] t12942 = true := by
  decide +kernel
def t4144 : CertTree := (.branch false t12962 [(0,t12963),(2,t12964),(3,t12965),(4,t12966),(7,t12967),(8,t12968)])
theorem t4144_ok : checkTreeNode 11 72 6 [0,1,0,0,0,3,2,0,0,4] [] [] t4144 = true := by
  dsimp only [t4144, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t12962_ok,t12963_ok,t12964_ok,t12965_ok,t12966_ok,t12967_ok,t12968_ok]
  decide +kernel
def t4143 : CertTree := (.branch false t12956 [(0,t12957),(2,t12958),(3,t12959),(5,t12960),(7,t12961)])
theorem t4143_ok : checkTreeNode 11 72 6 [0,1,0,0,3,0,2,0,5,4] [] [] t4143 = true := by
  dsimp only [t4143, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t12956_ok,t12957_ok,t12958_ok,t12959_ok,t12960_ok,t12961_ok]
  decide +kernel
def t4142 : CertTree := (.dual 10002 [(1176,p 0x15292814939120c51a58a3107),(295,p 0x15292814939120c5165863107),(294,p 0x54a4a05863185),(1176,p 0x3)] [])
theorem t4142_ok : checkTreeNode 11 72 6 [0,1,0,0,3,0,2,5,0,4] [] [] t4142 = true := by
  decide +kernel
def t4141 : CertTree := (.dual 9998 [(431,p 0x1554a41c520c29052278e310d),(86,p 0x1554a41c520c29051e58a3107),(1681,p 0x5512107123863105),(733,p 0x2929084205)] [])
theorem t4141_ok : checkTreeNode 11 72 6 [0,1,0,0,3,5,2,0,0,4] [] [] t4141 = true := by
  decide +kernel
def t4140 : CertTree := (.dual 10000 [(1111,p 0x1554a41c890628831058a310b),(1667,p 0x149485)] [])
theorem t4140_ok : checkTreeNode 11 72 6 [0,1,0,5,3,0,2,0,0,4] [] [] t4140 = true := by
  decide +kernel
def t4139 : CertTree := (.dual 9999 [(106,p 0x1554a41ca92628f1c830e410b),(426,p 0x1554a41c890628f14830a410b),(585,p 0x1554a41c890628b14830a4107),(372,p 0x2a890838f1cc50a4207),(2234,p 0x129485)] [])
theorem t4139_ok : checkTreeNode 11 72 6 [0,1,5,0,3,0,2,0,0,4] [] [] t4139 = true := by
  decide +kernel
def t4138 : CertTree := (.advance 0 2 t12955)
theorem t4138_ok : checkTreeNode 11 72 6 [5,1,0,0,3,0,2,0,0,4] [] [] t4138 = true := by
  dsimp only [t4138, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t12955_ok]
  decide +kernel
def t4137 : CertTree := (.dual 30 [(1,p 0x2aa94839520c51e68a310b),(2,p 0x2aa9483911cc51a5883109),(2,p 0xa94840f18c5163863107),(1,p 0x525218c6084205),(9,p 0x3)] [])
theorem t4137_ok : checkTreeNode 11 72 6 [0,1,0,0,3,0,2,0,0,4] [5] [] t4137 = true := by
  decide +kernel
def t4136 : CertTree := (.branch false t12949 [(0,t12950),(2,t12951),(3,t12952),(5,t12953),(7,t12954)])
theorem t4136_ok : checkTreeNode 11 72 6 [0,1,0,0,3,0,2,0,4,5] [] [] t4136 = true := by
  dsimp only [t4136, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t12949_ok,t12950_ok,t12951_ok,t12952_ok,t12953_ok,t12954_ok]
  decide +kernel
def t4135 : CertTree := (.dual 30 [(1,p 0x2a5292294814a39520c51e68a310b),(2,p 0x2a5292294814a3911cc51a5883109),(2,p 0x15294914a40f18c5163863107),(1,p 0x2a529218c6084205),(9,p 0x14a503)] [])
theorem t4135_ok : checkTreeNode 11 72 6 [0,1,0,0,3,0,2,5,4,0] [] [] t4135 = true := by
  decide +kernel
def t4134 : CertTree := (.dual 30 [(1,p 0x2a529254a41c520c21051e68a310b),(2,p 0x1529492a520e21061a5883109),(2,p 0x2a52922908163863107),(1,p 0x152949084205),(9,p 0x14a503)] [])
theorem t4134_ok : checkTreeNode 11 72 6 [0,1,0,0,3,5,2,0,4,0] [] [] t4134 = true := by
  decide +kernel
def t4133 : CertTree := (.dual 9999 [(667,p 0x2a529254a41c98e628731058a3109),(666,p 0x2a529254a41c88e62873105883109),(4667,p 0x14a503)] [])
theorem t4133_ok : checkTreeNode 11 72 6 [0,1,0,5,3,0,2,0,4,0] [] [] t4133 = true := by
  decide +kernel
def t4132 : CertTree := (.dual 10000 [(769,p 0x2a529254a41c992628f18830a410b),(385,p 0x1529492a520e3c731458a4187),(5000,p 0x14a503)] [])
theorem t4132_ok : checkTreeNode 11 72 6 [0,1,5,0,3,0,2,0,4,0] [] [] t4132 = true := by
  decide +kernel
def t4131 : CertTree := (.dual 10001 [(909,p 0x2a529254a41c990628f2c518828c2),(455,p 0x2a52924c941c78e628b1c318818c2),(227,p 0x294a0e18c4),(5227,p 0x5294)] [])
theorem t4131_ok : checkTreeNode 11 72 6 [5,1,0,0,3,0,2,0,4,0] [] [] t4131 = true := by
  decide +kernel
def t4130 : CertTree := (.dual 30 [(1,p 0x54a524a94839520c51e68a310b),(2,p 0x54a524a9483911cc51a5883109),(2,p 0x15294914840f18c5163863107),(1,p 0x2a529218c6084205),(9,p 0x14a503)] [])
theorem t4130_ok : checkTreeNode 11 72 6 [0,1,0,0,3,0,2,0,4,0] [5] [] t4130 = true := by
  decide +kernel
def t4129 : CertTree := (.branch false t12942 [(2,t12943),(3,t12944),(5,t12945),(7,t12946),(8,t12947),(9,t12948)])
theorem t4129_ok : checkTreeNode 11 72 6 [4,1,0,0,3,0,2,0,0,0] [] [] t4129 = true := by
  dsimp only [t4129, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t12942_ok,t12943_ok,t12944_ok,t12945_ok,t12946_ok,t12947_ok,t12948_ok]
  decide +kernel
def t995 : CertTree := (.advance 5 7 t4144)
theorem t995_ok : checkTreeNode 11 72 5 [0,1,0,0,0,3,2,0,0,4] [] [] t995 = true := by
  dsimp only [t995, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t4144_ok]
  decide +kernel
def t994 : CertTree := (.dual 10001 [(294,p 0x54a524a94838a41889e68c3109),(662,p 0x54a524a94838a41879e4883109),(1103,p 0xa94a4884206923863105),(441,p 0x54a5245923863105),(147,p 0x54a5245884205),(441,p 0x152949084205),(956,p 0x14a505)] [])
theorem t994_ok : checkTreeNode 11 72 5 [0,1,0,0,0,3,2,0,4,0] [] [] t994 = true := by
  decide +kernel
def t993 : CertTree := (.dual 30 [(1,p 0x555292814938a49889e68a310b),(2,p 0x2aa94940a49c79a5883109),(2,p 0x1554a4a06963863107),(1,p 0x54a4a45884205),(9,p 0x14a503)] [])
theorem t993_ok : checkTreeNode 11 72 5 [0,1,0,0,0,3,2,4,0,0] [] [] t993 = true := by
  decide +kernel
def t992 : CertTree := (.dual 30 [(1,p 0x55554a41c520c21051e68a310b),(2,p 0x2aaaa520e21061a5883109),(2,p 0x5552908163863107),(1,p 0x152929084205),(9,p 0x14a503)] [])
theorem t992_ok : checkTreeNode 11 72 5 [0,1,0,0,4,3,2,0,0,0] [] [] t992 = true := by
  decide +kernel
def t991 : CertTree := (.dual 9999 [(667,p 0x55554a41c4a0c3c729058a3109),(666,p 0x55554a41c420c3c72905883109),(1334,p 0xa929483),(3333,p 0x14a503)] [])
theorem t991_ok : checkTreeNode 11 72 5 [0,1,0,4,0,3,2,0,0,0] [] [] t991 = true := by
  decide +kernel
def t990 : CertTree := (.conflictDup 1 3 5 7)
theorem t990_ok : checkTreeNode 11 72 5 [0,1,4,0,0,3,2,0,0,0] [] [] t990 = true := by
  decide +kernel
def t989 : CertTree := (.conflictDup 0 2 5 7)
theorem t989_ok : checkTreeNode 11 72 5 [4,1,0,0,0,3,2,0,0,0] [] [] t989 = true := by
  decide +kernel
def t988 : CertTree := (.dual 30 [(1,p 0xaaaa94838a41889e68a310b),(2,p 0xaaaa94838841879a5883109),(2,p 0x1554a4206963863107),(1,p 0x54a4a45884205),(9,p 0x14a503)] [])
theorem t988_ok : checkTreeNode 11 72 5 [0,1,0,0,0,3,2,0,0,0] [4] [] t988 = true := by
  decide +kernel
def t987 : CertTree := (.branch false t4137 [(0,t4138),(2,t4139),(3,t4140),(5,t4141),(7,t4142),(8,t4143)])
theorem t987_ok : checkTreeNode 11 72 5 [0,1,0,0,3,0,2,0,0,4] [] [] t987 = true := by
  dsimp only [t987, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t4137_ok,t4138_ok,t4139_ok,t4140_ok,t4141_ok,t4142_ok,t4143_ok]
  decide +kernel
def t986 : CertTree := (.branch false t4130 [(0,t4131),(2,t4132),(3,t4133),(5,t4134),(7,t4135),(9,t4136)])
theorem t986_ok : checkTreeNode 11 72 5 [0,1,0,0,3,0,2,0,4,0] [] [] t986 = true := by
  dsimp only [t986, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t4130_ok,t4131_ok,t4132_ok,t4133_ok,t4134_ok,t4135_ok,t4136_ok]
  decide +kernel
def t985 : CertTree := (.dual 10002 [(333,p 0x555292814939120c51a5883109),(1000,p 0x55529281493911cc51a5883109),(334,p 0x55529281493911cc5163863105),(3333,p 0x14a503)] [])
theorem t985_ok : checkTreeNode 11 72 5 [0,1,0,0,3,0,2,4,0,0] [] [] t985 = true := by
  decide +kernel
def t984 : CertTree := (.dual 9999 [(571,p 0x55554a41c520c29051e68c310d),(858,p 0x55529081a3863107),(285,p 0x155484203863105),(286,p 0x2a9908405),(2857,p 0x14a503)] [])
theorem t984_ok : checkTreeNode 11 72 5 [0,1,0,0,3,4,2,0,0,0] [] [] t984 = true := by
  decide +kernel
def t983 : CertTree := (.dual 9999 [(667,p 0x55554a41c98e628731058a3109),(666,p 0x55554a41c88e62873105883109),(1334,p 0xa929483),(3333,p 0x14a503)] [])
theorem t983_ok : checkTreeNode 11 72 5 [0,1,0,4,3,0,2,0,0,0] [] [] t983 = true := by
  decide +kernel
def t982 : CertTree := (.dual 10001 [(667,p 0x55554a41c890628d14830a410b),(666,p 0x55554941c78e628b14830a4107),(1334,p 0x1554842068c6287),(666,p 0x14a503)] [])
theorem t982_ok : checkTreeNode 11 72 5 [0,1,4,0,3,0,2,0,0,0] [] [] t982 = true := by
  decide +kernel
def t981 : CertTree := (.advance 0 2 t4129)
theorem t981_ok : checkTreeNode 11 72 5 [4,1,0,0,3,0,2,0,0,0] [] [] t981 = true := by
  dsimp only [t981, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t4129_ok]
  decide +kernel
def t980 : CertTree := (.dual 30 [(1,p 0xaaaa94839520c51e68a310b),(2,p 0xaaaa9483911cc51a5883109),(2,p 0x2aa94840f18c5163863107),(1,p 0x2a525218c6084205),(9,p 0x14a503)] [])
theorem t980_ok : checkTreeNode 11 72 5 [0,1,0,0,3,0,2,0,0,0] [4] [] t980 = true := by
  decide +kernel
def t169 : CertTree := (.dual 10002 [(395,p 0xaaa525055544d14830a4109),(789,p 0xaaa525055134b14830a4109),(132,p 0xaaa52504513491083084107),(263,p 0xaaa525044d3491083084107),(132,p 0x1554a4a089a6884207),(1842,p 0xa52868a5285),(131,p 0xa528318c),(1316,p 0x5294)] [])
theorem t169_ok : checkTreeNode 11 72 4 [0,1,3,0,0,0,0,2,0,0] [] [] t169 = true := by
  decide +kernel
def t167 : CertTree := (.dual 30 [(1,p 0x1554a4a0aaa89e68a310b),(2,p 0x1554a4a0aa279a5883109),(2,p 0x1554a4a079e6963863107),(1,p 0x54a4a479a5884205),(9,p 0x14a503)] [])
theorem t167_ok : checkTreeNode 11 72 4 [0,1,0,0,0,0,0,2,0,0] [3] [] t167 = true := by
  decide +kernel
def t164 : CertTree := (.dual 10000 [(256,p 0xaaa525029272699e58a3109),(1026,p 0xaaa525029272279a5883109),(256,p 0xaaa52502927227963863107),(257,p 0x1525290a5285),(3590,p 0x14a503)] [])
theorem t164_ok : checkTreeNode 11 72 4 [0,1,0,0,0,0,2,3,0,0] [] [] t164 = true := by
  decide +kernel
def t163 : CertTree := (.branch false t988 [(0,t989),(2,t990),(3,t991),(4,t992),(7,t993),(8,t994),(9,t995)])
theorem t163_ok : checkTreeNode 11 72 4 [0,1,0,0,0,3,2,0,0,0] [] [] t163 = true := by
  dsimp only [t163, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t988_ok,t989_ok,t990_ok,t991_ok,t992_ok,t993_ok,t994_ok,t995_ok]
  decide +kernel
def t162 : CertTree := (.branch false t980 [(0,t981),(2,t982),(3,t983),(5,t984),(7,t985),(8,t986),(9,t987)])
theorem t162_ok : checkTreeNode 11 72 4 [0,1,0,0,3,0,2,0,0,0] [] [] t162 = true := by
  dsimp only [t162, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t980_ok,t981_ok,t982_ok,t983_ok,t984_ok,t985_ok,t986_ok,t987_ok]
  decide +kernel
end Pure11L72
