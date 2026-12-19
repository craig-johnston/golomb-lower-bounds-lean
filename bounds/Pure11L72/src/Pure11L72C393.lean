import Pure11L72C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000

namespace Pure11L72
open LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge
open LeapsInBounds.Golomb
def t207758 : CertTree := (.conflictDup 1 3 8 10)
theorem t207758_ok : checkTreeNode 11 72 14 [1,2,13,5,9,12,6,4,7,8] [] [] t207758 = true := by
  decide +kernel
def t207757 : CertTree := (.dual 30 [(1,p 0x34518828c2),(2,p 0x2c418820c2),(2,p 0x1c318818c2)] [])
theorem t207757_ok : checkTreeNode 11 72 14 [1,2,0,5,9,12,6,4,7,8] [13] [] t207757 = true := by
  decide +kernel
def t183613 : CertTree := (.conflictDup 5 7 7 10)
theorem t183613_ok : checkTreeNode 11 72 13 [1,2,0,5,8,12,7,4,6,9] [] [] t183613 = true := by
  decide +kernel
def t183612 : CertTree := (.conflictDup 0 3 8 10)
theorem t183612_ok : checkTreeNode 11 72 13 [1,2,12,5,8,0,7,4,6,9] [] [] t183612 = true := by
  decide +kernel
def t183611 : CertTree := (.dual 30 [(1,p 0x548314398834518828c2),(2,p 0x44731431882c418820c2),(2,p 0x1e318a1c318818c2),(1,p 0x318c)] [])
theorem t183611_ok : checkTreeNode 11 72 13 [1,2,0,5,8,0,7,4,6,9] [12] [] t183611 = true := by
  decide +kernel
def t183610 : CertTree := (.branch false t207757 [(2,t207758)])
theorem t183610_ok : checkTreeNode 11 72 13 [1,2,0,5,9,12,6,4,7,8] [] [] t183610 = true := by
  dsimp only [t183610, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t207757_ok,t207758_ok]
  decide +kernel
def t183609 : CertTree := (.conflictDup 0 3 8 10)
theorem t183609_ok : checkTreeNode 11 72 13 [1,2,12,5,9,0,6,4,7,8] [] [] t183609 = true := by
  decide +kernel
def t183608 : CertTree := (.dual 30 [(1,p 0x548314398834518828c2),(2,p 0x44731431882c418820c2),(2,p 0x1e318a1c318818c2),(1,p 0x318c)] [])
theorem t183608_ok : checkTreeNode 11 72 13 [1,2,0,5,9,0,6,4,7,8] [12] [] t183608 = true := by
  decide +kernel
def t151271 : CertTree := (.conflictDup 0 3 8 10)
theorem t151271_ok : checkTreeNode 11 72 12 [1,2,11,5,10,7,9,4,8,6] [] [] t151271 = true := by
  decide +kernel
def t151270 : CertTree := (.dual 30 [(1,p 0x34518828c2),(2,p 0x2c418820c2),(2,p 0x1c318818c2)] [])
theorem t151270_ok : checkTreeNode 11 72 12 [1,2,0,5,10,7,9,4,8,6] [11] [] t151270 = true := by
  decide +kernel
def t151269 : CertTree := (.conflictDup 3 6 6 10)
theorem t151269_ok : checkTreeNode 11 72 12 [1,2,0,5,9,11,8,4,6,7] [] [] t151269 = true := by
  decide +kernel
def t151268 : CertTree := (.conflictDup 1 3 8 10)
theorem t151268_ok : checkTreeNode 11 72 12 [1,2,11,5,9,0,8,4,6,7] [] [] t151268 = true := by
  decide +kernel
def t151267 : CertTree := (.dual 30 [(1,p 0x548314398834518828c2),(2,p 0x44731431882c418820c2),(2,p 0x1e318a1c318818c2),(1,p 0x318c)] [])
theorem t151267_ok : checkTreeNode 11 72 12 [1,2,0,5,9,0,8,4,6,7] [11] [] t151267 = true := by
  decide +kernel
def t151266 : CertTree := (.branch false t183611 [(2,t183612),(5,t183613)])
theorem t151266_ok : checkTreeNode 11 72 12 [1,2,0,5,8,0,7,4,6,9] [] [] t151266 = true := by
  dsimp only [t151266, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t183611_ok,t183612_ok,t183613_ok]
  decide +kernel
def t151265 : CertTree := (.conflictDup 4 6 7 10)
theorem t151265_ok : checkTreeNode 11 72 12 [1,2,0,5,11,7,9,4,6,8] [] [] t151265 = true := by
  decide +kernel
def t151264 : CertTree := (.conflictDup 0 3 8 10)
theorem t151264_ok : checkTreeNode 11 72 12 [1,2,11,5,0,7,9,4,6,8] [] [] t151264 = true := by
  decide +kernel
def t151263 : CertTree := (.dual 30 [(1,p 0x22394834518828c2),(2,p 0x1e31482c418820c2),(2,p 0x1a29481c318818c2),(1,p 0x294a)] [])
theorem t151263_ok : checkTreeNode 11 72 12 [1,2,0,5,0,7,9,4,6,8] [11] [] t151263 = true := by
  decide +kernel
def t151262 : CertTree := (.conflictDup 4 6 7 10)
theorem t151262_ok : checkTreeNode 11 72 12 [1,2,0,5,7,11,9,4,6,8] [] [] t151262 = true := by
  decide +kernel
def t151261 : CertTree := (.conflictDup 0 3 8 10)
theorem t151261_ok : checkTreeNode 11 72 12 [1,2,11,5,7,0,9,4,6,8] [] [] t151261 = true := by
  decide +kernel
def t151260 : CertTree := (.dual 30 [(1,p 0x548314398834518828c2),(2,p 0x44731431882c418820c2),(2,p 0x1e318a1c318818c2),(1,p 0x318c)] [])
theorem t151260_ok : checkTreeNode 11 72 12 [1,2,0,5,7,0,9,4,6,8] [11] [] t151260 = true := by
  decide +kernel
def t151259 : CertTree := (.conflictDup 3 6 6 9)
theorem t151259_ok : checkTreeNode 11 72 12 [1,2,0,5,7,9,11,4,6,8] [] [] t151259 = true := by
  decide +kernel
def t151258 : CertTree := (.conflictDup 0 3 8 10)
theorem t151258_ok : checkTreeNode 11 72 12 [1,2,11,5,7,9,0,4,6,8] [] [] t151258 = true := by
  decide +kernel
def t151257 : CertTree := (.dual 30 [(1,p 0xa94730839439c834518828c2),(2,p 0x54839839ca2c418820c2),(2,p 0x1e39cc1c318818c2),(1,p 0x39ce)] [])
theorem t151257_ok : checkTreeNode 11 72 12 [1,2,0,5,7,9,0,4,6,8] [11] [] t151257 = true := by
  decide +kernel
def t151256 : CertTree := (.conflictDup 3 6 6 10)
theorem t151256_ok : checkTreeNode 11 72 12 [1,2,0,5,9,11,6,4,8,7] [] [] t151256 = true := by
  decide +kernel
def t151255 : CertTree := (.conflictDup 0 4 7 10)
theorem t151255_ok : checkTreeNode 11 72 12 [1,2,11,5,9,0,6,4,8,7] [] [] t151255 = true := by
  decide +kernel
def t151254 : CertTree := (.dual 30 [(1,p 0x548314398834518828c2),(2,p 0x44731431882c418820c2),(2,p 0x1e318a1c318818c2),(1,p 0x318c)] [])
theorem t151254_ok : checkTreeNode 11 72 12 [1,2,0,5,9,0,6,4,8,7] [11] [] t151254 = true := by
  decide +kernel
def t151253 : CertTree := (.conflictDup 3 5 8 10)
theorem t151253_ok : checkTreeNode 11 72 12 [1,2,0,5,11,8,6,4,9,7] [] [] t151253 = true := by
  decide +kernel
def t151252 : CertTree := (.conflictDup 2 4 8 10)
theorem t151252_ok : checkTreeNode 11 72 12 [1,2,11,5,0,8,6,4,9,7] [] [] t151252 = true := by
  decide +kernel
def t151251 : CertTree := (.dual 30 [(1,p 0x22394834518828c2),(2,p 0x1e31482c418820c2),(2,p 0x1a29481c318818c2),(1,p 0x294a)] [])
theorem t151251_ok : checkTreeNode 11 72 12 [1,2,0,5,0,8,6,4,9,7] [11] [] t151251 = true := by
  decide +kernel
def t151250 : CertTree := (.branch false t183608 [(2,t183609),(5,t183610)])
theorem t151250_ok : checkTreeNode 11 72 12 [1,2,0,5,9,0,6,4,7,8] [] [] t151250 = true := by
  dsimp only [t151250, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t183608_ok,t183609_ok,t183610_ok]
  decide +kernel
def t112777 : CertTree := (.conflictDup 4 6 6 9)
theorem t112777_ok : checkTreeNode 11 72 11 [1,2,0,5,9,10,8,4,7,6] [] [] t112777 = true := by
  decide +kernel
def t112776 : CertTree := (.conflictDup 0 3 8 10)
theorem t112776_ok : checkTreeNode 11 72 11 [1,2,10,5,9,0,8,4,7,6] [] [] t112776 = true := by
  decide +kernel
def t112775 : CertTree := (.dual 30 [(1,p 0x548314398834518828c2),(2,p 0x44731431882c418820c2),(2,p 0x1e318a1c318818c2),(1,p 0x318c)] [])
theorem t112775_ok : checkTreeNode 11 72 11 [1,2,0,5,9,0,8,4,7,6] [10] [] t112775 = true := by
  decide +kernel
def t112774 : CertTree := (.conflictDup 4 6 6 9)
theorem t112774_ok : checkTreeNode 11 72 11 [1,2,0,5,10,9,7,4,8,6] [] [] t112774 = true := by
  decide +kernel
def t112773 : CertTree := (.conflictDup 0 4 7 10)
theorem t112773_ok : checkTreeNode 11 72 11 [1,2,10,5,0,9,7,4,8,6] [] [] t112773 = true := by
  decide +kernel
def t112772 : CertTree := (.dual 30 [(1,p 0x22394834518828c2),(2,p 0x1e31482c418820c2),(2,p 0x1a29481c318818c2),(1,p 0x294a)] [])
theorem t112772_ok : checkTreeNode 11 72 11 [1,2,0,5,0,9,7,4,8,6] [10] [] t112772 = true := by
  decide +kernel
def t112771 : CertTree := (.conflictDup 3 5 7 9)
theorem t112771_ok : checkTreeNode 11 72 11 [1,2,0,5,9,8,7,4,10,6] [] [] t112771 = true := by
  decide +kernel
def t112770 : CertTree := (.conflictDup 2 4 5 7)
theorem t112770_ok : checkTreeNode 11 72 11 [1,2,10,5,9,8,7,4,0,6] [] [] t112770 = true := by
  decide +kernel
def t112769 : CertTree := (.dual 30 [(1,p 0xa94940a49c524c34518828c2),(2,p 0x54a4a0524e2c418820c2),(2,p 0x2a52501c318818c2),(1,p 0x5252)] [])
theorem t112769_ok : checkTreeNode 11 72 11 [1,2,0,5,9,8,7,4,0,6] [10] [] t112769 = true := by
  decide +kernel
def t112768 : CertTree := (.conflictDup 5 7 8 10)
theorem t112768_ok : checkTreeNode 11 72 11 [1,2,0,5,8,9,7,4,10,6] [] [] t112768 = true := by
  decide +kernel
def t112767 : CertTree := (.conflictDup 1 4 4 6)
theorem t112767_ok : checkTreeNode 11 72 11 [1,2,10,5,8,9,7,4,0,6] [] [] t112767 = true := by
  decide +kernel
def t112766 : CertTree := (.dual 30 [(1,p 0xa94940a49c524c34518828c2),(2,p 0x54a4a0524e2c418820c2),(2,p 0x2a52501c318818c2),(1,p 0x5252)] [])
theorem t112766_ok : checkTreeNode 11 72 11 [1,2,0,5,8,9,7,4,0,6] [10] [] t112766 = true := by
  decide +kernel
def t112765 : CertTree := (.branch false t151270 [(2,t151271)])
theorem t112765_ok : checkTreeNode 11 72 11 [1,2,0,5,10,7,9,4,8,6] [] [] t112765 = true := by
  dsimp only [t112765, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t151270_ok,t151271_ok]
  decide +kernel
def t112764 : CertTree := (.conflictDup 0 4 7 10)
theorem t112764_ok : checkTreeNode 11 72 11 [1,2,10,5,0,7,9,4,8,6] [] [] t112764 = true := by
  decide +kernel
def t112763 : CertTree := (.dual 30 [(1,p 0x22394834518828c2),(2,p 0x1e31482c418820c2),(2,p 0x1a29481c318818c2),(1,p 0x294a)] [])
theorem t112763_ok : checkTreeNode 11 72 11 [1,2,0,5,0,7,9,4,8,6] [10] [] t112763 = true := by
  decide +kernel
def t112762 : CertTree := (.conflictDup 4 6 8 10)
theorem t112762_ok : checkTreeNode 11 72 11 [1,2,0,5,9,7,8,4,10,6] [] [] t112762 = true := by
  decide +kernel
def t112761 : CertTree := (.conflictDup 1 3 6 8)
theorem t112761_ok : checkTreeNode 11 72 11 [1,2,10,5,9,7,8,4,0,6] [] [] t112761 = true := by
  decide +kernel
def t112760 : CertTree := (.dual 30 [(1,p 0xa94940a49c524c34518828c2),(2,p 0x54a4a0524e2c418820c2),(2,p 0x2a52501c318818c2),(1,p 0x5252)] [])
theorem t112760_ok : checkTreeNode 11 72 11 [1,2,0,5,9,7,8,4,0,6] [10] [] t112760 = true := by
  decide +kernel
def t112759 : CertTree := (.conflictDup 3 6 7 10)
theorem t112759_ok : checkTreeNode 11 72 11 [1,2,0,5,7,8,9,4,10,6] [] [] t112759 = true := by
  decide +kernel
def t112758 : CertTree := (.conflictDup 0 3 6 8)
theorem t112758_ok : checkTreeNode 11 72 11 [1,2,10,5,7,8,9,4,0,6] [] [] t112758 = true := by
  decide +kernel
def t112757 : CertTree := (.dual 30 [(1,p 0xa94940a49c524c34518828c2),(2,p 0x54a4a0524e2c418820c2),(2,p 0x2a52501c318818c2),(1,p 0x5252)] [])
theorem t112757_ok : checkTreeNode 11 72 11 [1,2,0,5,7,8,9,4,0,6] [10] [] t112757 = true := by
  decide +kernel
def t112756 : CertTree := (.branch false t151267 [(2,t151268),(5,t151269)])
theorem t112756_ok : checkTreeNode 11 72 11 [1,2,0,5,9,0,8,4,6,7] [] [] t112756 = true := by
  dsimp only [t112756, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t151267_ok,t151268_ok,t151269_ok]
  decide +kernel
def t112755 : CertTree := (.advance 6 8 t151266)
theorem t112755_ok : checkTreeNode 11 72 11 [1,2,0,5,8,0,7,4,6,9] [] [] t112755 = true := by
  dsimp only [t112755, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t151266_ok]
  decide +kernel
def t112754 : CertTree := (.branch false t151263 [(2,t151264),(4,t151265)])
theorem t112754_ok : checkTreeNode 11 72 11 [1,2,0,5,0,7,9,4,6,8] [] [] t112754 = true := by
  dsimp only [t112754, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t151263_ok,t151264_ok,t151265_ok]
  decide +kernel
def t112753 : CertTree := (.branch false t151260 [(2,t151261),(5,t151262)])
theorem t112753_ok : checkTreeNode 11 72 11 [1,2,0,5,7,0,9,4,6,8] [] [] t112753 = true := by
  dsimp only [t112753, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t151260_ok,t151261_ok,t151262_ok]
  decide +kernel
def t112752 : CertTree := (.branch false t151257 [(2,t151258),(6,t151259)])
theorem t112752_ok : checkTreeNode 11 72 11 [1,2,0,5,7,9,0,4,6,8] [] [] t112752 = true := by
  dsimp only [t112752, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t151257_ok,t151258_ok,t151259_ok]
  decide +kernel
def t112751 : CertTree := (.branch false t151254 [(2,t151255),(5,t151256)])
theorem t112751_ok : checkTreeNode 11 72 11 [1,2,0,5,9,0,6,4,8,7] [] [] t112751 = true := by
  dsimp only [t112751, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t151254_ok,t151255_ok,t151256_ok]
  decide +kernel
def t112750 : CertTree := (.branch false t151251 [(2,t151252),(4,t151253)])
theorem t112750_ok : checkTreeNode 11 72 11 [1,2,0,5,0,8,6,4,9,7] [] [] t112750 = true := by
  dsimp only [t112750, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t151251_ok,t151252_ok,t151253_ok]
  decide +kernel
def t112749 : CertTree := (.advance 7 9 t151250)
theorem t112749_ok : checkTreeNode 11 72 11 [1,2,0,5,9,0,6,4,7,8] [] [] t112749 = true := by
  dsimp only [t112749, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t151250_ok]
  decide +kernel
def t112748 : CertTree := (.conflictDup 4 6 8 10)
theorem t112748_ok : checkTreeNode 11 72 11 [1,2,0,5,10,6,8,4,9,7] [] [] t112748 = true := by
  decide +kernel
def t112747 : CertTree := (.conflictDup 0 3 7 9)
theorem t112747_ok : checkTreeNode 11 72 11 [1,2,10,5,0,6,8,4,9,7] [] [] t112747 = true := by
  decide +kernel
def t112746 : CertTree := (.dual 30 [(1,p 0x22394834518828c2),(2,p 0x1e31482c418820c2),(2,p 0x1a29481c318818c2),(1,p 0x294a)] [])
theorem t112746_ok : checkTreeNode 11 72 11 [1,2,0,5,0,6,8,4,9,7] [10] [] t112746 = true := by
  decide +kernel
def t112745 : CertTree := (.conflictDup 5 7 8 10)
theorem t112745_ok : checkTreeNode 11 72 11 [1,2,0,5,8,6,10,4,7,9] [] [] t112745 = true := by
  decide +kernel
def t112744 : CertTree := (.conflictDup 0 3 3 5)
theorem t112744_ok : checkTreeNode 11 72 11 [1,2,10,5,8,6,0,4,7,9] [] [] t112744 = true := by
  decide +kernel
def t112743 : CertTree := (.dual 30 [(1,p 0xa94730839439c834518828c2),(2,p 0x54839839ca2c418820c2),(2,p 0x1e39cc1c318818c2),(1,p 0x39ce)] [])
theorem t112743_ok : checkTreeNode 11 72 11 [1,2,0,5,8,6,0,4,7,9] [10] [] t112743 = true := by
  decide +kernel
def t112742 : CertTree := (.conflictDup 5 7 7 10)
theorem t112742_ok : checkTreeNode 11 72 11 [1,2,0,5,6,10,9,4,8,7] [] [] t112742 = true := by
  decide +kernel
def t112741 : CertTree := (.conflictDup 2 4 8 10)
theorem t112741_ok : checkTreeNode 11 72 11 [1,2,10,5,6,0,9,4,8,7] [] [] t112741 = true := by
  decide +kernel
def t112740 : CertTree := (.dual 30 [(1,p 0x548314398834518828c2),(2,p 0x44731431882c418820c2),(2,p 0x1e318a1c318818c2),(1,p 0x318c)] [])
theorem t112740_ok : checkTreeNode 11 72 11 [1,2,0,5,6,0,9,4,8,7] [10] [] t112740 = true := by
  decide +kernel
def t112739 : CertTree := (.conflictDup 4 6 8 10)
theorem t112739_ok : checkTreeNode 11 72 11 [1,2,0,5,6,10,8,4,9,7] [] [] t112739 = true := by
  decide +kernel
def t112738 : CertTree := (.conflictDup 0 3 7 9)
theorem t112738_ok : checkTreeNode 11 72 11 [1,2,10,5,6,0,8,4,9,7] [] [] t112738 = true := by
  decide +kernel
def t112737 : CertTree := (.dual 30 [(1,p 0x548314398834518828c2),(2,p 0x44731431882c418820c2),(2,p 0x1e318a1c318818c2),(1,p 0x318c)] [])
theorem t112737_ok : checkTreeNode 11 72 11 [1,2,0,5,6,0,8,4,9,7] [10] [] t112737 = true := by
  decide +kernel
def t112736 : CertTree := (.conflictDup 4 6 6 8)
theorem t112736_ok : checkTreeNode 11 72 11 [1,2,0,5,6,8,10,4,9,7] [] [] t112736 = true := by
  decide +kernel
def t112735 : CertTree := (.conflictDup 0 3 7 9)
theorem t112735_ok : checkTreeNode 11 72 11 [1,2,10,5,6,8,0,4,9,7] [] [] t112735 = true := by
  decide +kernel
def t112734 : CertTree := (.dual 30 [(1,p 0xa94730839439c834518828c2),(2,p 0x54839839ca2c418820c2),(2,p 0x1e39cc1c318818c2),(1,p 0x39ce)] [])
theorem t112734_ok : checkTreeNode 11 72 11 [1,2,0,5,6,8,0,4,9,7] [10] [] t112734 = true := by
  decide +kernel
def t112733 : CertTree := (.conflictDup 5 7 8 10)
theorem t112733_ok : checkTreeNode 11 72 11 [1,2,0,5,6,8,9,4,10,7] [] [] t112733 = true := by
  decide +kernel
def t112732 : CertTree := (.conflictDup 0 3 6 8)
theorem t112732_ok : checkTreeNode 11 72 11 [1,2,10,5,6,8,9,4,0,7] [] [] t112732 = true := by
  decide +kernel
def t112731 : CertTree := (.dual 30 [(1,p 0xa94940a49c524c34518828c2),(2,p 0x54a4a0524e2c418820c2),(2,p 0x2a52501c318818c2),(1,p 0x5252)] [])
theorem t112731_ok : checkTreeNode 11 72 11 [1,2,0,5,6,8,9,4,0,7] [10] [] t112731 = true := by
  decide +kernel
def t73619 : CertTree := (.conflictDup 5 7 7 10)
theorem t73619_ok : checkTreeNode 11 72 10 [1,2,0,5,0,9,8,4,7,6] [] [] t73619 = true := by
  decide +kernel
def t73618 : CertTree := (.branch false t112775 [(2,t112776),(5,t112777)])
theorem t73618_ok : checkTreeNode 11 72 10 [1,2,0,5,9,0,8,4,7,6] [] [] t73618 = true := by
  dsimp only [t73618, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t112775_ok,t112776_ok,t112777_ok]
  decide +kernel
def t73617 : CertTree := (.conflictDup 0 4 7 10)
theorem t73617_ok : checkTreeNode 11 72 10 [1,2,9,5,0,0,8,4,7,6] [] [] t73617 = true := by
  decide +kernel
def t73616 : CertTree := (.dual 30 [(1,p 0xaa2394834518828c2),(2,p 0x89e31482c418820c2),(2,p 0x79a29481c318818c2),(1,p 0x1a294a)] [])
theorem t73616_ok : checkTreeNode 11 72 10 [1,2,0,5,0,0,8,4,7,6] [9] [] t73616 = true := by
  decide +kernel
def t73615 : CertTree := (.conflictDup 6 8 8 10)
theorem t73615_ok : checkTreeNode 11 72 10 [1,2,0,5,0,8,9,4,7,6] [] [] t73615 = true := by
  decide +kernel
def t73614 : CertTree := (.conflictDup 4 6 7 10)
theorem t73614_ok : checkTreeNode 11 72 10 [1,2,0,5,9,8,0,4,7,6] [] [] t73614 = true := by
  decide +kernel
def t73613 : CertTree := (.conflictDup 0 4 7 10)
theorem t73613_ok : checkTreeNode 11 72 10 [1,2,9,5,0,8,0,4,7,6] [] [] t73613 = true := by
  decide +kernel
def t73612 : CertTree := (.dual 30 [(1,p 0x1528e622394834518828c2),(2,p 0x1520e61e31482c418820c2),(2,p 0xf1ce61a29481c318818c2),(1,p 0x739c294a)] [])
theorem t73612_ok : checkTreeNode 11 72 10 [1,2,0,5,0,8,0,4,7,6] [9] [] t73612 = true := by
  decide +kernel
def t73611 : CertTree := (.branch false t112772 [(2,t112773),(4,t112774)])
theorem t73611_ok : checkTreeNode 11 72 10 [1,2,0,5,0,9,7,4,8,6] [] [] t73611 = true := by
  dsimp only [t73611, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t112772_ok,t112773_ok,t112774_ok]
  decide +kernel
def t73610 : CertTree := (.conflictDup 3 5 8 10)
theorem t73610_ok : checkTreeNode 11 72 10 [1,2,0,5,9,0,7,4,8,6] [] [] t73610 = true := by
  decide +kernel
def t73609 : CertTree := (.conflictDup 2 4 8 10)
theorem t73609_ok : checkTreeNode 11 72 10 [1,2,9,5,0,0,7,4,8,6] [] [] t73609 = true := by
  decide +kernel
def t73608 : CertTree := (.dual 30 [(1,p 0xaa2394834518828c2),(2,p 0x89e31482c418820c2),(2,p 0x79a29481c318818c2),(1,p 0x1a294a)] [])
theorem t73608_ok : checkTreeNode 11 72 10 [1,2,0,5,0,0,7,4,8,6] [9] [] t73608 = true := by
  decide +kernel
def t73607 : CertTree := (.conflictDup 5 7 8 10)
theorem t73607_ok : checkTreeNode 11 72 10 [1,2,0,5,0,8,7,4,9,6] [] [] t73607 = true := by
  decide +kernel
def t73606 : CertTree := (.branch false t112769 [(2,t112770),(8,t112771)])
theorem t73606_ok : checkTreeNode 11 72 10 [1,2,0,5,9,8,7,4,0,6] [] [] t73606 = true := by
  dsimp only [t73606, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t112769_ok,t112770_ok,t112771_ok]
  decide +kernel
def t73605 : CertTree := (.conflictDup 1 3 6 8)
theorem t73605_ok : checkTreeNode 11 72 10 [1,2,9,5,0,8,7,4,0,6] [] [] t73605 = true := by
  decide +kernel
def t73604 : CertTree := (.dual 30 [(1,p 0x54a4a0524e292622394834518828c2),(2,p 0x2a525029271e31482c418820c2),(2,p 0x1529281a29481c318818c2),(1,p 0xa4a4294a)] [])
theorem t73604_ok : checkTreeNode 11 72 10 [1,2,0,5,0,8,7,4,0,6] [9] [] t73604 = true := by
  decide +kernel
def t73603 : CertTree := (.conflictDup 3 5 7 9)
theorem t73603_ok : checkTreeNode 11 72 10 [1,2,0,5,8,0,7,4,9,6] [] [] t73603 = true := by
  decide +kernel
def t73602 : CertTree := (.branch false t112766 [(2,t112767),(8,t112768)])
theorem t73602_ok : checkTreeNode 11 72 10 [1,2,0,5,8,9,7,4,0,6] [] [] t73602 = true := by
  dsimp only [t73602, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t112766_ok,t112767_ok,t112768_ok]
  decide +kernel
def t73601 : CertTree := (.conflictDup 1 3 6 8)
theorem t73601_ok : checkTreeNode 11 72 10 [1,2,9,5,8,0,7,4,0,6] [] [] t73601 = true := by
  decide +kernel
def t73600 : CertTree := (.dual 30 [(1,p 0x54a4a0524e548314398834518828c2),(2,p 0x54a4a0524e44731431882c418820c2),(2,p 0x1529281e318a1c318818c2),(1,p 0xa4a4318c)] [])
theorem t73600_ok : checkTreeNode 11 72 10 [1,2,0,5,8,0,7,4,0,6] [9] [] t73600 = true := by
  decide +kernel
def t73599 : CertTree := (.branch false t112763 [(2,t112764),(4,t112765)])
theorem t73599_ok : checkTreeNode 11 72 10 [1,2,0,5,0,7,9,4,8,6] [] [] t73599 = true := by
  dsimp only [t73599, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t112763_ok,t112764_ok,t112765_ok]
  decide +kernel
def t73598 : CertTree := (.conflictDup 3 5 8 10)
theorem t73598_ok : checkTreeNode 11 72 10 [1,2,0,5,9,7,0,4,8,6] [] [] t73598 = true := by
  decide +kernel
def t73597 : CertTree := (.conflictDup 2 4 8 10)
theorem t73597_ok : checkTreeNode 11 72 10 [1,2,9,5,0,7,0,4,8,6] [] [] t73597 = true := by
  decide +kernel
def t73596 : CertTree := (.dual 30 [(1,p 0x1528e622394834518828c2),(2,p 0x1520e61e31482c418820c2),(2,p 0xf1ce61a29481c318818c2),(1,p 0x739c294a)] [])
theorem t73596_ok : checkTreeNode 11 72 10 [1,2,0,5,0,7,0,4,8,6] [9] [] t73596 = true := by
  decide +kernel
def t73595 : CertTree := (.conflictDup 5 7 8 10)
theorem t73595_ok : checkTreeNode 11 72 10 [1,2,0,5,0,7,8,4,9,6] [] [] t73595 = true := by
  decide +kernel
def t73594 : CertTree := (.branch false t112760 [(2,t112761),(8,t112762)])
theorem t73594_ok : checkTreeNode 11 72 10 [1,2,0,5,9,7,8,4,0,6] [] [] t73594 = true := by
  dsimp only [t73594, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t112760_ok,t112761_ok,t112762_ok]
  decide +kernel
def t73593 : CertTree := (.conflictDup 0 3 6 8)
theorem t73593_ok : checkTreeNode 11 72 10 [1,2,9,5,0,7,8,4,0,6] [] [] t73593 = true := by
  decide +kernel
def t73592 : CertTree := (.dual 30 [(1,p 0x54a4a0524e292622394834518828c2),(2,p 0x2a525029271e31482c418820c2),(2,p 0x1529281a29481c318818c2),(1,p 0xa4a4294a)] [])
theorem t73592_ok : checkTreeNode 11 72 10 [1,2,0,5,0,7,8,4,0,6] [9] [] t73592 = true := by
  decide +kernel
def t73591 : CertTree := (.conflictDup 4 6 8 10)
theorem t73591_ok : checkTreeNode 11 72 10 [1,2,0,5,8,7,0,4,9,6] [] [] t73591 = true := by
  decide +kernel
def t73590 : CertTree := (.conflictDup 3 5 6 8)
theorem t73590_ok : checkTreeNode 11 72 10 [1,2,0,5,8,7,9,4,0,6] [] [] t73590 = true := by
  decide +kernel
def t73589 : CertTree := (.dual 30 [(1,p 0x54a4a0a94730839439c8),(2,p 0x2a525054839839ca),(2,p 0x1529281e39cc),(1,p 0xa4a439ce)] [])
theorem t73589_ok : checkTreeNode 11 72 10 [1,2,9,5,8,7,0,4,0,6] [] [] t73589 = true := by
  decide +kernel
def t73588 : CertTree := (.dual 30 [(1,p 0x54a4a0a94730839439c834518828c2),(2,p 0x2a525054839839ca2c418820c2),(2,p 0x1529281e39cc1c318818c2),(1,p 0xa4a439ce)] [])
theorem t73588_ok : checkTreeNode 11 72 10 [1,2,0,5,8,7,0,4,0,6] [9] [] t73588 = true := by
  decide +kernel
def t73587 : CertTree := (.conflictDup 4 6 8 10)
theorem t73587_ok : checkTreeNode 11 72 10 [1,2,0,5,7,8,0,4,9,6] [] [] t73587 = true := by
  decide +kernel
def t73586 : CertTree := (.branch false t112757 [(2,t112758),(8,t112759)])
theorem t73586_ok : checkTreeNode 11 72 10 [1,2,0,5,7,8,9,4,0,6] [] [] t73586 = true := by
  dsimp only [t73586, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t112757_ok,t112758_ok,t112759_ok]
  decide +kernel
def t73585 : CertTree := (.conflictDup 0 3 3 5)
theorem t73585_ok : checkTreeNode 11 72 10 [1,2,9,5,7,8,0,4,0,6] [] [] t73585 = true := by
  decide +kernel
def t73584 : CertTree := (.dual 30 [(1,p 0x54a4a0a94730839439c834518828c2),(2,p 0x2a525054839839ca2c418820c2),(2,p 0x1529281e39cc1c318818c2),(1,p 0xa4a439ce)] [])
theorem t73584_ok : checkTreeNode 11 72 10 [1,2,0,5,7,8,0,4,0,6] [9] [] t73584 = true := by
  decide +kernel
def t73583 : CertTree := (.conflictDup 5 7 7 10)
theorem t73583_ok : checkTreeNode 11 72 10 [1,2,0,5,0,9,8,4,6,7] [] [] t73583 = true := by
  decide +kernel
def t73582 : CertTree := (.advance 7 9 t112756)
theorem t73582_ok : checkTreeNode 11 72 10 [1,2,0,5,9,0,8,4,6,7] [] [] t73582 = true := by
  dsimp only [t73582, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t112756_ok]
  decide +kernel
def t73581 : CertTree := (.conflictDup 0 4 7 10)
theorem t73581_ok : checkTreeNode 11 72 10 [1,2,9,5,0,0,8,4,6,7] [] [] t73581 = true := by
  decide +kernel
def t73580 : CertTree := (.dual 30 [(1,p 0xaa2394834518828c2),(2,p 0x89e31482c418820c2),(2,p 0x79a29481c318818c2),(1,p 0x1a294a)] [])
theorem t73580_ok : checkTreeNode 11 72 10 [1,2,0,5,0,0,8,4,6,7] [9] [] t73580 = true := by
  decide +kernel
def t73579 : CertTree := (.conflictDup 6 8 8 10)
theorem t73579_ok : checkTreeNode 11 72 10 [1,2,0,5,0,8,9,4,6,7] [] [] t73579 = true := by
  decide +kernel
def t73578 : CertTree := (.conflictDup 4 6 7 10)
theorem t73578_ok : checkTreeNode 11 72 10 [1,2,0,5,9,8,0,4,6,7] [] [] t73578 = true := by
  decide +kernel
def t73577 : CertTree := (.conflictDup 0 4 7 10)
theorem t73577_ok : checkTreeNode 11 72 10 [1,2,9,5,0,8,0,4,6,7] [] [] t73577 = true := by
  decide +kernel
def t73576 : CertTree := (.dual 30 [(1,p 0x1528e622394834518828c2),(2,p 0x1520e61e31482c418820c2),(2,p 0xf1ce61a29481c318818c2),(1,p 0x739c294a)] [])
theorem t73576_ok : checkTreeNode 11 72 10 [1,2,0,5,0,8,0,4,6,7] [9] [] t73576 = true := by
  decide +kernel
def t73575 : CertTree := (.dual 10002 [(1667,p 0x1e314824418820c2),(1666,p 0x294a)] [])
theorem t73575_ok : checkTreeNode 11 72 10 [1,2,0,5,0,9,7,4,6,8] [] [] t73575 = true := by
  decide +kernel
def t73574 : CertTree := (.conflictDup 3 5 8 10)
theorem t73574_ok : checkTreeNode 11 72 10 [1,2,0,5,9,0,7,4,6,8] [] [] t73574 = true := by
  decide +kernel
def t73573 : CertTree := (.conflictDup 2 4 8 10)
theorem t73573_ok : checkTreeNode 11 72 10 [1,2,9,5,0,0,7,4,6,8] [] [] t73573 = true := by
  decide +kernel
def t73572 : CertTree := (.dual 30 [(1,p 0xaa2394834518828c2),(2,p 0x89e31482c418820c2),(2,p 0x79a29481c318818c2),(1,p 0x1a294a)] [])
theorem t73572_ok : checkTreeNode 11 72 10 [1,2,0,5,0,0,7,4,6,8] [9] [] t73572 = true := by
  decide +kernel
def t73571 : CertTree := (.advance 7 9 t112755)
theorem t73571_ok : checkTreeNode 11 72 10 [1,2,0,5,8,0,7,4,6,9] [] [] t73571 = true := by
  dsimp only [t73571, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t112755_ok]
  decide +kernel
def t73570 : CertTree := (.conflictDup 4 6 6 9)
theorem t73570_ok : checkTreeNode 11 72 10 [1,2,0,5,8,9,7,4,6,0] [] [] t73570 = true := by
  decide +kernel
def t73569 : CertTree := (.conflictDup 0 4 6 9)
theorem t73569_ok : checkTreeNode 11 72 10 [1,2,9,5,8,0,7,4,6,0] [] [] t73569 = true := by
  decide +kernel
def t73568 : CertTree := (.dual 30 [(1,p 0xa94a48a520528e548314398834518828c2),(2,p 0xa94a48a520528e44731431882c418820c2),(2,p 0x2a529229481e318a1c318818c2),(1,p 0x54a524318c),(9,p 0x5294)] [])
theorem t73568_ok : checkTreeNode 11 72 10 [1,2,0,5,8,0,7,4,6,0] [9] [] t73568 = true := by
  decide +kernel
def t73567 : CertTree := (.advance 7 9 t112754)
theorem t73567_ok : checkTreeNode 11 72 10 [1,2,0,5,0,7,9,4,6,8] [] [] t73567 = true := by
  dsimp only [t73567, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t112754_ok]
  decide +kernel
def t73566 : CertTree := (.conflictDup 3 5 8 10)
theorem t73566_ok : checkTreeNode 11 72 10 [1,2,0,5,9,7,0,4,6,8] [] [] t73566 = true := by
  decide +kernel
def t73565 : CertTree := (.conflictDup 2 4 8 10)
theorem t73565_ok : checkTreeNode 11 72 10 [1,2,9,5,0,7,0,4,6,8] [] [] t73565 = true := by
  decide +kernel
def t73564 : CertTree := (.dual 30 [(1,p 0x1528e622394834518828c2),(2,p 0x1520e61e31482c418820c2),(2,p 0xf1ce61a29481c318818c2),(1,p 0x739c294a)] [])
theorem t73564_ok : checkTreeNode 11 72 10 [1,2,0,5,0,7,0,4,6,8] [9] [] t73564 = true := by
  decide +kernel
def t73563 : CertTree := (.conflictDup 4 6 8 10)
theorem t73563_ok : checkTreeNode 11 72 10 [1,2,0,5,8,7,0,4,6,9] [] [] t73563 = true := by
  decide +kernel
def t73562 : CertTree := (.conflictDup 3 5 6 8)
theorem t73562_ok : checkTreeNode 11 72 10 [1,2,0,5,8,7,9,4,6,0] [] [] t73562 = true := by
  decide +kernel
def t73561 : CertTree := (.dual 30 [(1,p 0xa94a48a520a94730839439c8),(2,p 0x54a524529054839839ca),(2,p 0x2a529229481e39cc),(1,p 0x54a52439ce),(9,p 0x5294)] [])
theorem t73561_ok : checkTreeNode 11 72 10 [1,2,9,5,8,7,0,4,6,0] [] [] t73561 = true := by
  decide +kernel
def t73560 : CertTree := (.dual 30 [(1,p 0xa94a48a520a94730839439c834518828c2),(2,p 0x54a524529054839839ca2c418820c2),(2,p 0x2a529229481e39cc1c318818c2),(1,p 0x54a52439ce),(9,p 0x5294)] [])
theorem t73560_ok : checkTreeNode 11 72 10 [1,2,0,5,8,7,0,4,6,0] [9] [] t73560 = true := by
  decide +kernel
def t73559 : CertTree := (.advance 7 9 t112753)
theorem t73559_ok : checkTreeNode 11 72 10 [1,2,0,5,7,0,9,4,6,8] [] [] t73559 = true := by
  dsimp only [t73559, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t112753_ok]
  decide +kernel
def t73558 : CertTree := (.advance 7 9 t112752)
theorem t73558_ok : checkTreeNode 11 72 10 [1,2,0,5,7,9,0,4,6,8] [] [] t73558 = true := by
  dsimp only [t73558, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t112752_ok]
  decide +kernel
def t73557 : CertTree := (.conflictDup 2 4 8 10)
theorem t73557_ok : checkTreeNode 11 72 10 [1,2,9,5,7,0,0,4,6,8] [] [] t73557 = true := by
  decide +kernel
def t73556 : CertTree := (.dual 30 [(1,p 0x15548314398834518828c2),(2,p 0x1544731431882c418820c2),(2,p 0x79e318a1c318818c2),(1,p 0x1e318c)] [])
theorem t73556_ok : checkTreeNode 11 72 10 [1,2,0,5,7,0,0,4,6,8] [9] [] t73556 = true := by
  decide +kernel
def t73555 : CertTree := (.conflictDup 4 6 8 10)
theorem t73555_ok : checkTreeNode 11 72 10 [1,2,0,5,7,8,0,4,6,9] [] [] t73555 = true := by
  decide +kernel
def t73554 : CertTree := (.dual 30 [(1,p 0x15294914a40a51c528c34518828c2),(2,p 0xa94a48a520528e2c418820c2),(2,p 0x54a52452901c318818c2),(1,p 0x2a5292),(9,p 0x5294)] [])
theorem t73554_ok : checkTreeNode 11 72 10 [1,2,0,5,7,8,9,4,6,0] [] [] t73554 = true := by
  decide +kernel
def t73553 : CertTree := (.conflictDup 0 3 3 5)
theorem t73553_ok : checkTreeNode 11 72 10 [1,2,9,5,7,8,0,4,6,0] [] [] t73553 = true := by
  decide +kernel
def t73552 : CertTree := (.dual 30 [(1,p 0xa94a48a520a94730839439c834518828c2),(2,p 0x54a524529054839839ca2c418820c2),(2,p 0x2a529229481e39cc1c318818c2),(1,p 0x54a52439ce),(9,p 0x5294)] [])
theorem t73552_ok : checkTreeNode 11 72 10 [1,2,0,5,7,8,0,4,6,0] [9] [] t73552 = true := by
  decide +kernel
def t73551 : CertTree := (.conflictDup 5 7 8 10)
theorem t73551_ok : checkTreeNode 11 72 10 [1,2,0,5,0,9,6,4,8,7] [] [] t73551 = true := by
  decide +kernel
def t73550 : CertTree := (.advance 6 8 t112751)
theorem t73550_ok : checkTreeNode 11 72 10 [1,2,0,5,9,0,6,4,8,7] [] [] t73550 = true := by
  dsimp only [t73550, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t112751_ok]
  decide +kernel
def t73549 : CertTree := (.conflictDup 0 3 7 9)
theorem t73549_ok : checkTreeNode 11 72 10 [1,2,9,5,0,0,6,4,8,7] [] [] t73549 = true := by
  decide +kernel
def t73548 : CertTree := (.dual 30 [(1,p 0xaa2394834518828c2),(2,p 0x89e31482c418820c2),(2,p 0x79a29481c318818c2),(1,p 0x1a294a)] [])
theorem t73548_ok : checkTreeNode 11 72 10 [1,2,0,5,0,0,6,4,8,7] [9] [] t73548 = true := by
  decide +kernel
def t73547 : CertTree := (.advance 6 8 t112750)
theorem t73547_ok : checkTreeNode 11 72 10 [1,2,0,5,0,8,6,4,9,7] [] [] t73547 = true := by
  dsimp only [t73547, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t112750_ok]
  decide +kernel
def t73546 : CertTree := (.conflictDup 3 5 5 7)
theorem t73546_ok : checkTreeNode 11 72 10 [1,2,0,5,9,8,6,4,0,7] [] [] t73546 = true := by
  decide +kernel
def t73545 : CertTree := (.conflictDup 2 4 5 7)
theorem t73545_ok : checkTreeNode 11 72 10 [1,2,9,5,0,8,6,4,0,7] [] [] t73545 = true := by
  decide +kernel
def t73544 : CertTree := (.dual 30 [(1,p 0x54a4a0524e292622394834518828c2),(2,p 0x2a525029271e31482c418820c2),(2,p 0x1529281a29481c318818c2),(1,p 0xa4a4294a)] [])
theorem t73544_ok : checkTreeNode 11 72 10 [1,2,0,5,0,8,6,4,0,7] [9] [] t73544 = true := by
  decide +kernel
def t73543 : CertTree := (.conflictDup 3 5 7 9)
theorem t73543_ok : checkTreeNode 11 72 10 [1,2,0,5,8,0,6,4,9,7] [] [] t73543 = true := by
  decide +kernel
def t73542 : CertTree := (.dual 9 [(1,p 0xa94940a49c4a4c2c518828c2)] [])
theorem t73542_ok : checkTreeNode 11 72 10 [1,2,0,5,8,9,6,4,0,7] [] [] t73542 = true := by
  decide +kernel
def t73541 : CertTree := (.dual 30 [(1,p 0xa94940a49ca9062873103186),(2,p 0x54a4a0524e4473143188),(2,p 0x1529281e318a),(1,p 0xa4a4318c)] [])
theorem t73541_ok : checkTreeNode 11 72 10 [1,2,9,5,8,0,6,4,0,7] [] [] t73541 = true := by
  decide +kernel
def t73540 : CertTree := (.dual 30 [(1,p 0x54a4a0524e548314398834518828c2),(2,p 0x54a4a0524e44731431882c418820c2),(2,p 0x1529281e318a1c318818c2),(1,p 0xa4a4318c)] [])
theorem t73540_ok : checkTreeNode 11 72 10 [1,2,0,5,8,0,6,4,0,7] [9] [] t73540 = true := by
  decide +kernel
def t73539 : CertTree := (.conflictDup 5 7 8 10)
theorem t73539_ok : checkTreeNode 11 72 10 [1,2,0,5,0,9,6,4,7,8] [] [] t73539 = true := by
  decide +kernel
def t73538 : CertTree := (.advance 6 8 t112749)
theorem t73538_ok : checkTreeNode 11 72 10 [1,2,0,5,9,0,6,4,7,8] [] [] t73538 = true := by
  dsimp only [t73538, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t112749_ok]
  decide +kernel
def t73537 : CertTree := (.conflictDup 1 3 7 9)
theorem t73537_ok : checkTreeNode 11 72 10 [1,2,9,5,0,0,6,4,7,8] [] [] t73537 = true := by
  decide +kernel
def t73536 : CertTree := (.dual 30 [(1,p 0xaa2394834518828c2),(2,p 0x89e31482c418820c2),(2,p 0x79a29481c318818c2),(1,p 0x1a294a)] [])
theorem t73536_ok : checkTreeNode 11 72 10 [1,2,0,5,0,0,6,4,7,8] [9] [] t73536 = true := by
  decide +kernel
def t73535 : CertTree := (.conflictDup 5 7 8 10)
theorem t73535_ok : checkTreeNode 11 72 10 [1,2,0,5,0,6,9,4,8,7] [] [] t73535 = true := by
  decide +kernel
def t73534 : CertTree := (.conflictDup 4 6 8 10)
theorem t73534_ok : checkTreeNode 11 72 10 [1,2,0,5,9,6,0,4,8,7] [] [] t73534 = true := by
  decide +kernel
def t73533 : CertTree := (.conflictDup 0 3 7 9)
theorem t73533_ok : checkTreeNode 11 72 10 [1,2,9,5,0,6,0,4,8,7] [] [] t73533 = true := by
  decide +kernel
def t73532 : CertTree := (.dual 30 [(1,p 0x1528e622394834518828c2),(2,p 0x1520e61e31482c418820c2),(2,p 0xf1ce61a29481c318818c2),(1,p 0x739c294a)] [])
theorem t73532_ok : checkTreeNode 11 72 10 [1,2,0,5,0,6,0,4,8,7] [9] [] t73532 = true := by
  decide +kernel
def t73531 : CertTree := (.branch false t112746 [(2,t112747),(4,t112748)])
theorem t73531_ok : checkTreeNode 11 72 10 [1,2,0,5,0,6,8,4,9,7] [] [] t73531 = true := by
  dsimp only [t73531, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t112746_ok,t112747_ok,t112748_ok]
  decide +kernel
def t73530 : CertTree := (.conflictDup 3 5 5 7)
theorem t73530_ok : checkTreeNode 11 72 10 [1,2,0,5,9,6,8,4,0,7] [] [] t73530 = true := by
  decide +kernel
def t73529 : CertTree := (.conflictDup 0 3 6 8)
theorem t73529_ok : checkTreeNode 11 72 10 [1,2,9,5,0,6,8,4,0,7] [] [] t73529 = true := by
  decide +kernel
def t73528 : CertTree := (.dual 30 [(1,p 0x54a4a0524e292622394834518828c2),(2,p 0x2a525029271e31482c418820c2),(2,p 0x1529281a29481c318818c2),(1,p 0xa4a4294a)] [])
theorem t73528_ok : checkTreeNode 11 72 10 [1,2,0,5,0,6,8,4,0,7] [9] [] t73528 = true := by
  decide +kernel
def t73527 : CertTree := (.conflictDup 3 5 7 9)
theorem t73527_ok : checkTreeNode 11 72 10 [1,2,0,5,8,6,0,4,9,7] [] [] t73527 = true := by
  decide +kernel
def t73526 : CertTree := (.conflictDup 3 5 6 8)
theorem t73526_ok : checkTreeNode 11 72 10 [1,2,0,5,8,6,9,4,0,7] [] [] t73526 = true := by
  decide +kernel
def t73525 : CertTree := (.conflictDup 2 4 4 6)
theorem t73525_ok : checkTreeNode 11 72 10 [1,2,9,5,8,6,0,4,0,7] [] [] t73525 = true := by
  decide +kernel
def t73524 : CertTree := (.dual 30 [(1,p 0x54a4a0a94730839439c834518828c2),(2,p 0x2a525054839839ca2c418820c2),(2,p 0x1529281e39cc1c318818c2),(1,p 0xa4a439ce)] [])
theorem t73524_ok : checkTreeNode 11 72 10 [1,2,0,5,8,6,0,4,0,7] [9] [] t73524 = true := by
  decide +kernel
def t73523 : CertTree := (.conflictDup 5 7 8 10)
theorem t73523_ok : checkTreeNode 11 72 10 [1,2,0,5,0,6,9,4,7,8] [] [] t73523 = true := by
  decide +kernel
def t73522 : CertTree := (.conflictDup 4 6 8 10)
theorem t73522_ok : checkTreeNode 11 72 10 [1,2,0,5,9,6,0,4,7,8] [] [] t73522 = true := by
  decide +kernel
def t73521 : CertTree := (.conflictDup 1 3 7 9)
theorem t73521_ok : checkTreeNode 11 72 10 [1,2,9,5,0,6,0,4,7,8] [] [] t73521 = true := by
  decide +kernel
def t73520 : CertTree := (.dual 30 [(1,p 0x1528e622394834518828c2),(2,p 0x1520e61e31482c418820c2),(2,p 0xf1ce61a29481c318818c2),(1,p 0x739c294a)] [])
theorem t73520_ok : checkTreeNode 11 72 10 [1,2,0,5,0,6,0,4,7,8] [9] [] t73520 = true := by
  decide +kernel
def t73519 : CertTree := (.branch false t112743 [(2,t112744),(6,t112745)])
theorem t73519_ok : checkTreeNode 11 72 10 [1,2,0,5,8,6,0,4,7,9] [] [] t73519 = true := by
  dsimp only [t73519, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t112743_ok,t112744_ok,t112745_ok]
  decide +kernel
def t73518 : CertTree := (.conflictDup 3 5 6 8)
theorem t73518_ok : checkTreeNode 11 72 10 [1,2,0,5,8,6,9,4,7,0] [] [] t73518 = true := by
  decide +kernel
def t73517 : CertTree := (.conflictDup 1 3 7 9)
theorem t73517_ok : checkTreeNode 11 72 10 [1,2,9,5,8,6,0,4,7,0] [] [] t73517 = true := by
  decide +kernel
def t73516 : CertTree := (.dual 30 [(1,p 0xa94a48a520a94730839439c834518828c2),(2,p 0x54a524529054839839ca2c418820c2),(2,p 0x2a529229481e39cc1c318818c2),(1,p 0x54a52439ce),(9,p 0x5294)] [])
theorem t73516_ok : checkTreeNode 11 72 10 [1,2,0,5,8,6,0,4,7,0] [9] [] t73516 = true := by
  decide +kernel
def t73515 : CertTree := (.conflictDup 4 6 7 9)
theorem t73515_ok : checkTreeNode 11 72 10 [1,2,0,5,7,6,0,4,9,8] [] [] t73515 = true := by
  decide +kernel
def t73514 : CertTree := (.conflictDup 4 6 6 8)
theorem t73514_ok : checkTreeNode 11 72 10 [1,2,0,5,7,6,9,4,0,8] [] [] t73514 = true := by
  decide +kernel
def t73513 : CertTree := (.conflictDup 0 3 3 5)
theorem t73513_ok : checkTreeNode 11 72 10 [1,2,9,5,7,6,0,4,0,8] [] [] t73513 = true := by
  decide +kernel
def t73512 : CertTree := (.dual 30 [(1,p 0x54a4a0a94730839439c834518828c2),(2,p 0x2a525054839839ca2c418820c2),(2,p 0x1529281e39cc1c318818c2),(1,p 0xa4a439ce)] [])
theorem t73512_ok : checkTreeNode 11 72 10 [1,2,0,5,7,6,0,4,0,8] [9] [] t73512 = true := by
  decide +kernel
def t73511 : CertTree := (.branch false t112740 [(2,t112741),(5,t112742)])
theorem t73511_ok : checkTreeNode 11 72 10 [1,2,0,5,6,0,9,4,8,7] [] [] t73511 = true := by
  dsimp only [t73511, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t112740_ok,t112741_ok,t112742_ok]
  decide +kernel
def t73510 : CertTree := (.conflictDup 4 6 8 10)
theorem t73510_ok : checkTreeNode 11 72 10 [1,2,0,5,6,9,0,4,8,7] [] [] t73510 = true := by
  decide +kernel
def t73509 : CertTree := (.conflictDup 0 3 7 9)
theorem t73509_ok : checkTreeNode 11 72 10 [1,2,9,5,6,0,0,4,8,7] [] [] t73509 = true := by
  decide +kernel
def t73508 : CertTree := (.dual 30 [(1,p 0x15548314398834518828c2),(2,p 0x1544731431882c418820c2),(2,p 0x79e318a1c318818c2),(1,p 0x1e318c)] [])
theorem t73508_ok : checkTreeNode 11 72 10 [1,2,0,5,6,0,0,4,8,7] [9] [] t73508 = true := by
  decide +kernel
def t73507 : CertTree := (.branch false t112737 [(2,t112738),(5,t112739)])
theorem t73507_ok : checkTreeNode 11 72 10 [1,2,0,5,6,0,8,4,9,7] [] [] t73507 = true := by
  dsimp only [t73507, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t112737_ok,t112738_ok,t112739_ok]
  decide +kernel
def t73506 : CertTree := (.dual 9 [(1,p 0xa94940a49c4a4c2c518828c2)] [])
theorem t73506_ok : checkTreeNode 11 72 10 [1,2,0,5,6,9,8,4,0,7] [] [] t73506 = true := by
  decide +kernel
def t73505 : CertTree := (.conflictDup 0 3 6 8)
theorem t73505_ok : checkTreeNode 11 72 10 [1,2,9,5,6,0,8,4,0,7] [] [] t73505 = true := by
  decide +kernel
def t73504 : CertTree := (.dual 30 [(1,p 0x54a4a0524e548314398834518828c2),(2,p 0x54a4a0524e44731431882c418820c2),(2,p 0x1529281e318a1c318818c2),(1,p 0xa4a4318c)] [])
theorem t73504_ok : checkTreeNode 11 72 10 [1,2,0,5,6,0,8,4,0,7] [9] [] t73504 = true := by
  decide +kernel
def t73503 : CertTree := (.branch false t112734 [(2,t112735),(6,t112736)])
theorem t73503_ok : checkTreeNode 11 72 10 [1,2,0,5,6,8,0,4,9,7] [] [] t73503 = true := by
  dsimp only [t73503, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t112734_ok,t112735_ok,t112736_ok]
  decide +kernel
def t73502 : CertTree := (.branch false t112731 [(2,t112732),(8,t112733)])
theorem t73502_ok : checkTreeNode 11 72 10 [1,2,0,5,6,8,9,4,0,7] [] [] t73502 = true := by
  dsimp only [t73502, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t112731_ok,t112732_ok,t112733_ok]
  decide +kernel
def t73501 : CertTree := (.conflictDup 2 4 4 6)
theorem t73501_ok : checkTreeNode 11 72 10 [1,2,9,5,6,8,0,4,0,7] [] [] t73501 = true := by
  decide +kernel
def t73500 : CertTree := (.dual 30 [(1,p 0x54a4a0a94730839439c834518828c2),(2,p 0x2a525054839839ca2c418820c2),(2,p 0x1529281e39cc1c318818c2),(1,p 0xa4a439ce)] [])
theorem t73500_ok : checkTreeNode 11 72 10 [1,2,0,5,6,8,0,4,0,7] [9] [] t73500 = true := by
  decide +kernel
def t73499 : CertTree := (.conflictDup 4 6 7 9)
theorem t73499_ok : checkTreeNode 11 72 10 [1,2,0,5,6,7,0,4,9,8] [] [] t73499 = true := by
  decide +kernel
def t73498 : CertTree := (.conflictDup 4 6 6 8)
theorem t73498_ok : checkTreeNode 11 72 10 [1,2,0,5,6,7,9,4,0,8] [] [] t73498 = true := by
  decide +kernel
def t73497 : CertTree := (.conflictDup 1 3 3 5)
theorem t73497_ok : checkTreeNode 11 72 10 [1,2,9,5,6,7,0,4,0,8] [] [] t73497 = true := by
  decide +kernel
def t73496 : CertTree := (.dual 30 [(1,p 0x54a4a0a94730839439c834518828c2),(2,p 0x2a525054839839ca2c418820c2),(2,p 0x1529281e39cc1c318818c2),(1,p 0xa4a439ce)] [])
theorem t73496_ok : checkTreeNode 11 72 10 [1,2,0,5,6,7,0,4,0,8] [9] [] t73496 = true := by
  decide +kernel
def t41139 : CertTree := (.branch false t73616 [(2,t73617),(4,t73618),(5,t73619)])
theorem t41139_ok : checkTreeNode 11 72 9 [1,2,0,5,0,0,8,4,7,6] [] [] t41139 = true := by
  dsimp only [t41139, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t73616_ok,t73617_ok,t73618_ok,t73619_ok]
  decide +kernel
def t41138 : CertTree := (.branch false t73612 [(2,t73613),(4,t73614),(6,t73615)])
theorem t41138_ok : checkTreeNode 11 72 9 [1,2,0,5,0,8,0,4,7,6] [] [] t41138 = true := by
  dsimp only [t41138, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t73612_ok,t73613_ok,t73614_ok,t73615_ok]
  decide +kernel
def t41137 : CertTree := (.conflictDup 3 5 8 10)
theorem t41137_ok : checkTreeNode 11 72 9 [1,2,0,5,8,0,0,4,7,6] [] [] t41137 = true := by
  decide +kernel
def t41136 : CertTree := (.conflictDup 2 4 8 10)
theorem t41136_ok : checkTreeNode 11 72 9 [1,2,8,5,0,0,0,4,7,6] [] [] t41136 = true := by
  decide +kernel
def t41135 : CertTree := (.dual 30 [(1,p 0x2aaa2394834518828c2),(2,p 0x2a89e31482c418820c2),(2,p 0x1e79a29481c318818c2),(1,p 0x79a294a)] [])
theorem t41135_ok : checkTreeNode 11 72 9 [1,2,0,5,0,0,0,4,7,6] [8] [] t41135 = true := by
  decide +kernel
def t41134 : CertTree := (.branch false t73608 [(2,t73609),(4,t73610),(5,t73611)])
theorem t41134_ok : checkTreeNode 11 72 9 [1,2,0,5,0,0,7,4,8,6] [] [] t41134 = true := by
  dsimp only [t41134, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t73608_ok,t73609_ok,t73610_ok,t73611_ok]
  decide +kernel
def t41133 : CertTree := (.branch false t73604 [(2,t73605),(4,t73606),(8,t73607)])
theorem t41133_ok : checkTreeNode 11 72 9 [1,2,0,5,0,8,7,4,0,6] [] [] t41133 = true := by
  dsimp only [t41133, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t73604_ok,t73605_ok,t73606_ok,t73607_ok]
  decide +kernel
def t41132 : CertTree := (.branch false t73600 [(2,t73601),(5,t73602),(8,t73603)])
theorem t41132_ok : checkTreeNode 11 72 9 [1,2,0,5,8,0,7,4,0,6] [] [] t41132 = true := by
  dsimp only [t41132, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t73600_ok,t73601_ok,t73602_ok,t73603_ok]
  decide +kernel
def t41131 : CertTree := (.conflictDup 0 3 6 8)
theorem t41131_ok : checkTreeNode 11 72 9 [1,2,8,5,0,0,7,4,0,6] [] [] t41131 = true := by
  decide +kernel
def t41130 : CertTree := (.dual 30 [(1,p 0xa94940a49caa2394834518828c2),(2,p 0xa94940a49c89e31482c418820c2),(2,p 0x54a4a079a29481c318818c2),(1,p 0x29291a294a)] [])
theorem t41130_ok : checkTreeNode 11 72 9 [1,2,0,5,0,0,7,4,0,6] [8] [] t41130 = true := by
  decide +kernel
def t41129 : CertTree := (.branch false t73596 [(2,t73597),(4,t73598),(6,t73599)])
theorem t41129_ok : checkTreeNode 11 72 9 [1,2,0,5,0,7,0,4,8,6] [] [] t41129 = true := by
  dsimp only [t41129, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t73596_ok,t73597_ok,t73598_ok,t73599_ok]
  decide +kernel
def t41128 : CertTree := (.branch false t73592 [(2,t73593),(4,t73594),(8,t73595)])
theorem t41128_ok : checkTreeNode 11 72 9 [1,2,0,5,0,7,8,4,0,6] [] [] t41128 = true := by
  dsimp only [t41128, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t73592_ok,t73593_ok,t73594_ok,t73595_ok]
  decide +kernel
def t41127 : CertTree := (.branch false t73588 [(2,t73589),(6,t73590),(8,t73591)])
theorem t41127_ok : checkTreeNode 11 72 9 [1,2,0,5,8,7,0,4,0,6] [] [] t41127 = true := by
  dsimp only [t41127, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t73588_ok,t73589_ok,t73590_ok,t73591_ok]
  decide +kernel
def t41126 : CertTree := (.dual 4 [(1,p 0xa94941120e61a3148)] [])
theorem t41126_ok : checkTreeNode 11 72 9 [1,2,8,5,0,7,0,4,0,6] [] [] t41126 = true := by
  decide +kernel
def t41125 : CertTree := (.dual 30 [(1,p 0xa94941528e622394834518828c2),(2,p 0xa94941520e61e31482c418820c2),(2,p 0xa94940f1ce61a29481c318818c2),(1,p 0x14948739c294a)] [])
theorem t41125_ok : checkTreeNode 11 72 9 [1,2,0,5,0,7,0,4,0,6] [8] [] t41125 = true := by
  decide +kernel
def t41124 : CertTree := (.conflictDup 3 5 7 9)
theorem t41124_ok : checkTreeNode 11 72 9 [1,2,0,5,7,0,0,4,8,6] [] [] t41124 = true := by
  decide +kernel
def t41123 : CertTree := (.conflictDup 3 5 6 8)
theorem t41123_ok : checkTreeNode 11 72 9 [1,2,0,5,7,0,8,4,0,6] [] [] t41123 = true := by
  decide +kernel
def t41122 : CertTree := (.branch false t73584 [(2,t73585),(6,t73586),(8,t73587)])
theorem t41122_ok : checkTreeNode 11 72 9 [1,2,0,5,7,8,0,4,0,6] [] [] t41122 = true := by
  dsimp only [t41122, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t73584_ok,t73585_ok,t73586_ok,t73587_ok]
  decide +kernel
def t41121 : CertTree := (.dual 30 [(1,p 0x1529282aa9062873103186),(2,p 0xa9494154473143188),(2,p 0x54a4a079e318a),(1,p 0x29291e318c)] [])
theorem t41121_ok : checkTreeNode 11 72 9 [1,2,8,5,7,0,0,4,0,6] [] [] t41121 = true := by
  decide +kernel
def t41120 : CertTree := (.dual 30 [(1,p 0xa949415548314398834518828c2),(2,p 0xa94941544731431882c418820c2),(2,p 0x54a4a079e318a1c318818c2),(1,p 0x29291e318c)] [])
theorem t41120_ok : checkTreeNode 11 72 9 [1,2,0,5,7,0,0,4,0,6] [8] [] t41120 = true := by
  decide +kernel
def t41119 : CertTree := (.branch false t73580 [(2,t73581),(4,t73582),(5,t73583)])
theorem t41119_ok : checkTreeNode 11 72 9 [1,2,0,5,0,0,8,4,6,7] [] [] t41119 = true := by
  dsimp only [t41119, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t73580_ok,t73581_ok,t73582_ok,t73583_ok]
  decide +kernel
def t41118 : CertTree := (.branch false t73576 [(2,t73577),(4,t73578),(6,t73579)])
theorem t41118_ok : checkTreeNode 11 72 9 [1,2,0,5,0,8,0,4,6,7] [] [] t41118 = true := by
  dsimp only [t41118, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t73576_ok,t73577_ok,t73578_ok,t73579_ok]
  decide +kernel
def t41117 : CertTree := (.conflictDup 3 5 8 10)
theorem t41117_ok : checkTreeNode 11 72 9 [1,2,0,5,8,0,0,4,6,7] [] [] t41117 = true := by
  decide +kernel
def t41116 : CertTree := (.conflictDup 2 4 8 10)
theorem t41116_ok : checkTreeNode 11 72 9 [1,2,8,5,0,0,0,4,6,7] [] [] t41116 = true := by
  decide +kernel
def t41115 : CertTree := (.dual 30 [(1,p 0x2aaa2394834518828c2),(2,p 0x2a89e31482c418820c2),(2,p 0x1e79a29481c318818c2),(1,p 0x79a294a)] [])
theorem t41115_ok : checkTreeNode 11 72 9 [1,2,0,5,0,0,0,4,6,7] [8] [] t41115 = true := by
  decide +kernel
def t41114 : CertTree := (.branch false t73572 [(2,t73573),(4,t73574),(5,t73575)])
theorem t41114_ok : checkTreeNode 11 72 9 [1,2,0,5,0,0,7,4,6,8] [] [] t41114 = true := by
  dsimp only [t41114, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t73572_ok,t73573_ok,t73574_ok,t73575_ok]
  decide +kernel
def t41113 : CertTree := (.dual 10002 [(833,p 0x54a5245290294722394824418820c2),(834,p 0x54a524529029471e314824418820c2)] [])
theorem t41113_ok : checkTreeNode 11 72 9 [1,2,0,5,0,8,7,4,6,0] [] [] t41113 = true := by
  decide +kernel
def t41112 : CertTree := (.branch false t73568 [(2,t73569),(5,t73570),(9,t73571)])
theorem t41112_ok : checkTreeNode 11 72 9 [1,2,0,5,8,0,7,4,6,0] [] [] t41112 = true := by
  dsimp only [t41112, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t73568_ok,t73569_ok,t73570_ok,t73571_ok]
  decide +kernel
def t41111 : CertTree := (.conflictDup 1 3 7 9)
theorem t41111_ok : checkTreeNode 11 72 9 [1,2,8,5,0,0,7,4,6,0] [] [] t41111 = true := by
  decide +kernel
def t41110 : CertTree := (.dual 30 [(1,p 0x15294914a40a51caa2394834518828c2),(2,p 0x15294914a40a51c89e31482c418820c2),(2,p 0xa94a48a52079a29481c318818c2),(1,p 0x1529491a294a),(9,p 0x5294)] [])
theorem t41110_ok : checkTreeNode 11 72 9 [1,2,0,5,0,0,7,4,6,0] [8] [] t41110 = true := by
  decide +kernel
def t41109 : CertTree := (.branch false t73564 [(2,t73565),(4,t73566),(6,t73567)])
theorem t41109_ok : checkTreeNode 11 72 9 [1,2,0,5,0,7,0,4,6,8] [] [] t41109 = true := by
  dsimp only [t41109, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t73564_ok,t73565_ok,t73566_ok,t73567_ok]
  decide +kernel
def t41108 : CertTree := (.dual 10002 [(833,p 0x54a5245290294722394824418820c2),(834,p 0x54a524529029471e314824418820c2)] [])
theorem t41108_ok : checkTreeNode 11 72 9 [1,2,0,5,0,7,8,4,6,0] [] [] t41108 = true := by
  decide +kernel
def t41107 : CertTree := (.branch false t73560 [(2,t73561),(6,t73562),(9,t73563)])
theorem t41107_ok : checkTreeNode 11 72 9 [1,2,0,5,8,7,0,4,6,0] [] [] t41107 = true := by
  dsimp only [t41107, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t73560_ok,t73561_ok,t73562_ok,t73563_ok]
  decide +kernel
def t41106 : CertTree := (.conflictDup 1 3 7 9)
theorem t41106_ok : checkTreeNode 11 72 9 [1,2,8,5,0,7,0,4,6,0] [] [] t41106 = true := by
  decide +kernel
def t41105 : CertTree := (.dual 30 [(1,p 0x15294914a41528e622394834518828c2),(2,p 0x15294914a41520e61e31482c418820c2),(2,p 0x15294914a40f1ce61a29481c318818c2),(1,p 0xa94a48739c294a),(9,p 0x5294)] [])
theorem t41105_ok : checkTreeNode 11 72 9 [1,2,0,5,0,7,0,4,6,0] [8] [] t41105 = true := by
  decide +kernel
def t41104 : CertTree := (.branch false t73556 [(2,t73557),(5,t73558),(6,t73559)])
theorem t41104_ok : checkTreeNode 11 72 9 [1,2,0,5,7,0,0,4,6,8] [] [] t41104 = true := by
  dsimp only [t41104, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t73556_ok,t73557_ok,t73558_ok,t73559_ok]
  decide +kernel
def t41103 : CertTree := (.conflictDup 3 5 6 8)
theorem t41103_ok : checkTreeNode 11 72 9 [1,2,0,5,7,0,8,4,6,0] [] [] t41103 = true := by
  decide +kernel
def t41102 : CertTree := (.branch false t73552 [(2,t73553),(6,t73554),(9,t73555)])
theorem t41102_ok : checkTreeNode 11 72 9 [1,2,0,5,7,8,0,4,6,0] [] [] t41102 = true := by
  dsimp only [t41102, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t73552_ok,t73553_ok,t73554_ok,t73555_ok]
  decide +kernel
def t41101 : CertTree := (.conflictDup 1 3 7 9)
theorem t41101_ok : checkTreeNode 11 72 9 [1,2,8,5,7,0,0,4,6,0] [] [] t41101 = true := by
  decide +kernel
def t41100 : CertTree := (.dual 30 [(1,p 0x15294914a415548314398834518828c2),(2,p 0x15294914a41544731431882c418820c2),(2,p 0xa94a48a52079e318a1c318818c2),(1,p 0x1529491e318c),(9,p 0x5294)] [])
theorem t41100_ok : checkTreeNode 11 72 9 [1,2,0,5,7,0,0,4,6,0] [8] [] t41100 = true := by
  decide +kernel
def t41099 : CertTree := (.branch false t73548 [(2,t73549),(4,t73550),(5,t73551)])
theorem t41099_ok : checkTreeNode 11 72 9 [1,2,0,5,0,0,6,4,8,7] [] [] t41099 = true := by
  dsimp only [t41099, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t73548_ok,t73549_ok,t73550_ok,t73551_ok]
  decide +kernel
def t41098 : CertTree := (.branch false t73544 [(2,t73545),(4,t73546),(8,t73547)])
theorem t41098_ok : checkTreeNode 11 72 9 [1,2,0,5,0,8,6,4,0,7] [] [] t41098 = true := by
  dsimp only [t41098, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t73544_ok,t73545_ok,t73546_ok,t73547_ok]
  decide +kernel
def t41097 : CertTree := (.branch false t73540 [(2,t73541),(5,t73542),(8,t73543)])
theorem t41097_ok : checkTreeNode 11 72 9 [1,2,0,5,8,0,6,4,0,7] [] [] t41097 = true := by
  dsimp only [t41097, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t73540_ok,t73541_ok,t73542_ok,t73543_ok]
  decide +kernel
def t41096 : CertTree := (.conflictDup 1 3 6 8)
theorem t41096_ok : checkTreeNode 11 72 9 [1,2,8,5,0,0,6,4,0,7] [] [] t41096 = true := by
  decide +kernel
def t41095 : CertTree := (.dual 30 [(1,p 0xa94940a49caa2394834518828c2),(2,p 0xa94940a49c89e31482c418820c2),(2,p 0x54a4a079a29481c318818c2),(1,p 0x29291a294a)] [])
theorem t41095_ok : checkTreeNode 11 72 9 [1,2,0,5,0,0,6,4,0,7] [8] [] t41095 = true := by
  decide +kernel
def t41094 : CertTree := (.branch false t73536 [(2,t73537),(4,t73538),(5,t73539)])
theorem t41094_ok : checkTreeNode 11 72 9 [1,2,0,5,0,0,6,4,7,8] [] [] t41094 = true := by
  dsimp only [t41094, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t73536_ok,t73537_ok,t73538_ok,t73539_ok]
  decide +kernel
def t41093 : CertTree := (.dual 10002 [(833,p 0x54a5245290294722394824418820c2),(834,p 0x54a524529029471e314824418820c2)] [])
theorem t41093_ok : checkTreeNode 11 72 9 [1,2,0,5,0,8,6,4,7,0] [] [] t41093 = true := by
  decide +kernel
def t41092 : CertTree := (.dual 9 [(1,p 0xa94a48a520528e4c831439882c518828c2)] [])
theorem t41092_ok : checkTreeNode 11 72 9 [1,2,0,5,8,0,6,4,7,0] [] [] t41092 = true := by
  decide +kernel
def t41091 : CertTree := (.conflictDup 0 3 7 9)
theorem t41091_ok : checkTreeNode 11 72 9 [1,2,8,5,0,0,6,4,7,0] [] [] t41091 = true := by
  decide +kernel
def t41090 : CertTree := (.dual 30 [(1,p 0x15294914a40a51caa2394834518828c2),(2,p 0x15294914a40a51c89e31482c418820c2),(2,p 0xa94a48a52079a29481c318818c2),(1,p 0x1529491a294a),(9,p 0x5294)] [])
theorem t41090_ok : checkTreeNode 11 72 9 [1,2,0,5,0,0,6,4,7,0] [8] [] t41090 = true := by
  decide +kernel
def t41089 : CertTree := (.branch false t73532 [(2,t73533),(4,t73534),(6,t73535)])
theorem t41089_ok : checkTreeNode 11 72 9 [1,2,0,5,0,6,0,4,8,7] [] [] t41089 = true := by
  dsimp only [t41089, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t73532_ok,t73533_ok,t73534_ok,t73535_ok]
  decide +kernel
def t41088 : CertTree := (.branch false t73528 [(2,t73529),(4,t73530),(8,t73531)])
theorem t41088_ok : checkTreeNode 11 72 9 [1,2,0,5,0,6,8,4,0,7] [] [] t41088 = true := by
  dsimp only [t41088, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t73528_ok,t73529_ok,t73530_ok,t73531_ok]
  decide +kernel
def t41087 : CertTree := (.branch false t73524 [(2,t73525),(6,t73526),(8,t73527)])
theorem t41087_ok : checkTreeNode 11 72 9 [1,2,0,5,8,6,0,4,0,7] [] [] t41087 = true := by
  dsimp only [t41087, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t73524_ok,t73525_ok,t73526_ok,t73527_ok]
  decide +kernel
def t41086 : CertTree := (.dual 4 [(1,p 0xa94941120e61a3148)] [])
theorem t41086_ok : checkTreeNode 11 72 9 [1,2,8,5,0,6,0,4,0,7] [] [] t41086 = true := by
  decide +kernel
def t41085 : CertTree := (.dual 30 [(1,p 0xa94941528e622394834518828c2),(2,p 0xa94941520e61e31482c418820c2),(2,p 0xa94940f1ce61a29481c318818c2),(1,p 0x14948739c294a)] [])
theorem t41085_ok : checkTreeNode 11 72 9 [1,2,0,5,0,6,0,4,0,7] [8] [] t41085 = true := by
  decide +kernel
def t41084 : CertTree := (.branch false t73520 [(2,t73521),(4,t73522),(6,t73523)])
theorem t41084_ok : checkTreeNode 11 72 9 [1,2,0,5,0,6,0,4,7,8] [] [] t41084 = true := by
  dsimp only [t41084, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t73520_ok,t73521_ok,t73522_ok,t73523_ok]
  decide +kernel
def t41083 : CertTree := (.dual 10002 [(833,p 0x54a5245290294722394824418820c2),(834,p 0x54a524529029471e314824418820c2)] [])
theorem t41083_ok : checkTreeNode 11 72 9 [1,2,0,5,0,6,8,4,7,0] [] [] t41083 = true := by
  decide +kernel
def t41082 : CertTree := (.branch false t73516 [(2,t73517),(6,t73518),(9,t73519)])
theorem t41082_ok : checkTreeNode 11 72 9 [1,2,0,5,8,6,0,4,7,0] [] [] t41082 = true := by
  dsimp only [t41082, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t73516_ok,t73517_ok,t73518_ok,t73519_ok]
  decide +kernel
def t41081 : CertTree := (.conflictDup 0 3 7 9)
theorem t41081_ok : checkTreeNode 11 72 9 [1,2,8,5,0,6,0,4,7,0] [] [] t41081 = true := by
  decide +kernel
def t41080 : CertTree := (.dual 30 [(1,p 0x15294914a41528e622394834518828c2),(2,p 0x15294914a41520e61e31482c418820c2),(2,p 0x15294914a40f1ce61a29481c318818c2),(1,p 0xa94a48739c294a),(9,p 0x5294)] [])
theorem t41080_ok : checkTreeNode 11 72 9 [1,2,0,5,0,6,0,4,7,0] [8] [] t41080 = true := by
  decide +kernel
def t41079 : CertTree := (.branch false t73512 [(2,t73513),(6,t73514),(8,t73515)])
theorem t41079_ok : checkTreeNode 11 72 9 [1,2,0,5,7,6,0,4,0,8] [] [] t41079 = true := by
  dsimp only [t41079, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t73512_ok,t73513_ok,t73514_ok,t73515_ok]
  decide +kernel
def t41078 : CertTree := (.conflictDup 3 5 7 9)
theorem t41078_ok : checkTreeNode 11 72 9 [1,2,0,5,7,6,0,4,8,0] [] [] t41078 = true := by
  decide +kernel
def t41077 : CertTree := (.conflictDup 3 5 6 8)
theorem t41077_ok : checkTreeNode 11 72 9 [1,2,0,5,7,6,8,4,0,0] [] [] t41077 = true := by
  decide +kernel
def t41076 : CertTree := (.conflictDup 2 4 4 6)
theorem t41076_ok : checkTreeNode 11 72 9 [1,2,8,5,7,6,0,4,0,0] [] [] t41076 = true := by
  decide +kernel
def t41075 : CertTree := (.dual 30 [(1,p 0x1554a4a0a94730839439c834518828c2),(2,p 0xaaa525054839839ca2c418820c2),(2,p 0x55529281e39cc1c318818c2),(1,p 0x54a4a439ce),(9,p 0x5294)] [])
theorem t41075_ok : checkTreeNode 11 72 9 [1,2,0,5,7,6,0,4,0,0] [8] [] t41075 = true := by
  decide +kernel
def t41074 : CertTree := (.branch false t73508 [(2,t73509),(5,t73510),(6,t73511)])
theorem t41074_ok : checkTreeNode 11 72 9 [1,2,0,5,6,0,0,4,8,7] [] [] t41074 = true := by
  dsimp only [t41074, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t73508_ok,t73509_ok,t73510_ok,t73511_ok]
  decide +kernel
def t41073 : CertTree := (.branch false t73504 [(2,t73505),(5,t73506),(8,t73507)])
theorem t41073_ok : checkTreeNode 11 72 9 [1,2,0,5,6,0,8,4,0,7] [] [] t41073 = true := by
  dsimp only [t41073, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t73504_ok,t73505_ok,t73506_ok,t73507_ok]
  decide +kernel
def t41072 : CertTree := (.branch false t73500 [(2,t73501),(6,t73502),(8,t73503)])
theorem t41072_ok : checkTreeNode 11 72 9 [1,2,0,5,6,8,0,4,0,7] [] [] t41072 = true := by
  dsimp only [t41072, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t73500_ok,t73501_ok,t73502_ok,t73503_ok]
  decide +kernel
def t41071 : CertTree := (.conflictDup 0 3 3 5)
theorem t41071_ok : checkTreeNode 11 72 9 [1,2,8,5,6,0,0,4,0,7] [] [] t41071 = true := by
  decide +kernel
def t41070 : CertTree := (.dual 30 [(1,p 0xa949415548314398834518828c2),(2,p 0xa94941544731431882c418820c2),(2,p 0x54a4a079e318a1c318818c2),(1,p 0x29291e318c)] [])
theorem t41070_ok : checkTreeNode 11 72 9 [1,2,0,5,6,0,0,4,0,7] [8] [] t41070 = true := by
  decide +kernel
def t41069 : CertTree := (.branch false t73496 [(2,t73497),(6,t73498),(8,t73499)])
theorem t41069_ok : checkTreeNode 11 72 9 [1,2,0,5,6,7,0,4,0,8] [] [] t41069 = true := by
  dsimp only [t41069, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t73496_ok,t73497_ok,t73498_ok,t73499_ok]
  decide +kernel
def t41068 : CertTree := (.dual 12 [(1,p 0xa94a48a520a92730939441c834618830c2)] [])
theorem t41068_ok : checkTreeNode 11 72 9 [1,2,0,5,6,7,0,4,8,0] [] [] t41068 = true := by
  decide +kernel
def t41067 : CertTree := (.dual 30 [(1,p 0x2aa94940a49c524c34518828c2),(2,p 0x1554a4a0524e2c418820c2),(2,p 0xaaa52501c318818c2),(1,p 0x2a5252),(9,p 0x5294)] [])
theorem t41067_ok : checkTreeNode 11 72 9 [1,2,0,5,6,7,8,4,0,0] [] [] t41067 = true := by
  decide +kernel
def t41066 : CertTree := (.conflictDup 2 4 4 6)
theorem t41066_ok : checkTreeNode 11 72 9 [1,2,8,5,6,7,0,4,0,0] [] [] t41066 = true := by
  decide +kernel
def t41065 : CertTree := (.dual 30 [(1,p 0x1554a4a0a94730839439c834518828c2),(2,p 0xaaa525054839839ca2c418820c2),(2,p 0x55529281e39cc1c318818c2),(1,p 0x54a4a439ce),(9,p 0x5294)] [])
theorem t41065_ok : checkTreeNode 11 72 9 [1,2,0,5,6,7,0,4,0,0] [8] [] t41065 = true := by
  decide +kernel
def t19721 : CertTree := (.branch false t41135 [(2,t41136),(4,t41137),(5,t41138),(6,t41139)])
theorem t19721_ok : checkTreeNode 11 72 8 [1,2,0,5,0,0,0,4,7,6] [] [] t19721 = true := by
  dsimp only [t19721, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t41135_ok,t41136_ok,t41137_ok,t41138_ok,t41139_ok]
  decide +kernel
def t19720 : CertTree := (.branch false t41130 [(2,t41131),(4,t41132),(5,t41133),(8,t41134)])
theorem t19720_ok : checkTreeNode 11 72 8 [1,2,0,5,0,0,7,4,0,6] [] [] t19720 = true := by
  dsimp only [t19720, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t41130_ok,t41131_ok,t41132_ok,t41133_ok,t41134_ok]
  decide +kernel
def t19719 : CertTree := (.branch false t41125 [(2,t41126),(4,t41127),(6,t41128),(8,t41129)])
theorem t19719_ok : checkTreeNode 11 72 8 [1,2,0,5,0,7,0,4,0,6] [] [] t19719 = true := by
  dsimp only [t19719, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t41125_ok,t41126_ok,t41127_ok,t41128_ok,t41129_ok]
  decide +kernel
def t19718 : CertTree := (.branch false t41120 [(2,t41121),(5,t41122),(6,t41123),(8,t41124)])
theorem t19718_ok : checkTreeNode 11 72 8 [1,2,0,5,7,0,0,4,0,6] [] [] t19718 = true := by
  dsimp only [t19718, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t41120_ok,t41121_ok,t41122_ok,t41123_ok,t41124_ok]
  decide +kernel
def t19717 : CertTree := (.dual 10000 [(833,p 0xa94941144d18a40c51852882942),(1667,p 0x152928228962948)] [])
theorem t19717_ok : checkTreeNode 11 72 8 [1,2,7,5,0,0,0,4,0,6] [] [] t19717 = true := by
  decide +kernel
def t19716 : CertTree := (.dual 30 [(1,p 0x1529282aaa2394834518828c2),(2,p 0x1529282a89e31482c418820c2),(2,p 0x1529281e79a29481c318818c2),(1,p 0xa4a479a294a)] [])
theorem t19716_ok : checkTreeNode 11 72 8 [1,2,0,5,0,0,0,4,0,6] [7] [] t19716 = true := by
  decide +kernel
def t19715 : CertTree := (.branch false t41115 [(2,t41116),(4,t41117),(5,t41118),(6,t41119)])
theorem t19715_ok : checkTreeNode 11 72 8 [1,2,0,5,0,0,0,4,6,7] [] [] t19715 = true := by
  dsimp only [t19715, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t41115_ok,t41116_ok,t41117_ok,t41118_ok,t41119_ok]
  decide +kernel
def t19714 : CertTree := (.branch false t41110 [(2,t41111),(4,t41112),(5,t41113),(9,t41114)])
theorem t19714_ok : checkTreeNode 11 72 8 [1,2,0,5,0,0,7,4,6,0] [] [] t19714 = true := by
  dsimp only [t19714, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t41110_ok,t41111_ok,t41112_ok,t41113_ok,t41114_ok]
  decide +kernel
def t19713 : CertTree := (.branch false t41105 [(2,t41106),(4,t41107),(6,t41108),(9,t41109)])
theorem t19713_ok : checkTreeNode 11 72 8 [1,2,0,5,0,7,0,4,6,0] [] [] t19713 = true := by
  dsimp only [t19713, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t41105_ok,t41106_ok,t41107_ok,t41108_ok,t41109_ok]
  decide +kernel
def t19712 : CertTree := (.branch false t41100 [(2,t41101),(5,t41102),(6,t41103),(9,t41104)])
theorem t19712_ok : checkTreeNode 11 72 8 [1,2,0,5,7,0,0,4,6,0] [] [] t19712 = true := by
  dsimp only [t19712, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t41100_ok,t41101_ok,t41102_ok,t41103_ok,t41104_ok]
  decide +kernel
def t19711 : CertTree := (.conflictDup 0 3 7 9)
theorem t19711_ok : checkTreeNode 11 72 8 [1,2,7,5,0,0,0,4,6,0] [] [] t19711 = true := by
  decide +kernel
def t19710 : CertTree := (.dual 30 [(1,p 0x2a529229482aaa2394834518828c2),(2,p 0x2a529229482a89e31482c418820c2),(2,p 0x2a529229481e79a29481c318818c2),(1,p 0x54a52479a294a),(9,p 0x5294)] [])
theorem t19710_ok : checkTreeNode 11 72 8 [1,2,0,5,0,0,0,4,6,0] [7] [] t19710 = true := by
  decide +kernel
def t19709 : CertTree := (.branch false t41095 [(2,t41096),(4,t41097),(5,t41098),(8,t41099)])
theorem t19709_ok : checkTreeNode 11 72 8 [1,2,0,5,0,0,6,4,0,7] [] [] t19709 = true := by
  dsimp only [t19709, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t41095_ok,t41096_ok,t41097_ok,t41098_ok,t41099_ok]
  decide +kernel
def t19708 : CertTree := (.branch false t41090 [(2,t41091),(4,t41092),(5,t41093),(9,t41094)])
theorem t19708_ok : checkTreeNode 11 72 8 [1,2,0,5,0,0,6,4,7,0] [] [] t19708 = true := by
  dsimp only [t19708, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t41090_ok,t41091_ok,t41092_ok,t41093_ok,t41094_ok]
  decide +kernel
def t19707 : CertTree := (.dual 10002 [(833,p 0x1554a4a0524e252622394824418820c2),(834,p 0xaaa525025271e314824418820c2)] [])
theorem t19707_ok : checkTreeNode 11 72 8 [1,2,0,5,0,7,6,4,0,0] [] [] t19707 = true := by
  decide +kernel
def t19706 : CertTree := (.dual 9 [(1,p 0x1554a4a0524e4c831439882c518828c2),(2,p 0x2a4a52)] [])
theorem t19706_ok : checkTreeNode 11 72 8 [1,2,0,5,7,0,6,4,0,0] [] [] t19706 = true := by
  decide +kernel
def t19705 : CertTree := (.conflictDup 0 3 6 8)
theorem t19705_ok : checkTreeNode 11 72 8 [1,2,7,5,0,0,6,4,0,0] [] [] t19705 = true := by
  decide +kernel
def t19704 : CertTree := (.dual 30 [(1,p 0x2aa94940a49caa2394834518828c2),(2,p 0x2aa94940a49c89e31482c418820c2),(2,p 0x1554a4a079a29481c318818c2),(1,p 0x1529291a294a),(9,p 0x5294)] [])
theorem t19704_ok : checkTreeNode 11 72 8 [1,2,0,5,0,0,6,4,0,0] [7] [] t19704 = true := by
  decide +kernel
def t19703 : CertTree := (.branch false t41085 [(2,t41086),(4,t41087),(6,t41088),(8,t41089)])
theorem t19703_ok : checkTreeNode 11 72 8 [1,2,0,5,0,6,0,4,0,7] [] [] t19703 = true := by
  dsimp only [t19703, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t41085_ok,t41086_ok,t41087_ok,t41088_ok,t41089_ok]
  decide +kernel
def t19702 : CertTree := (.branch false t41080 [(2,t41081),(4,t41082),(6,t41083),(9,t41084)])
theorem t19702_ok : checkTreeNode 11 72 8 [1,2,0,5,0,6,0,4,7,0] [] [] t19702 = true := by
  dsimp only [t19702, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t41080_ok,t41081_ok,t41082_ok,t41083_ok,t41084_ok]
  decide +kernel
def t19701 : CertTree := (.dual 10002 [(833,p 0x1554a4a0524e252622394824418820c2),(834,p 0xaaa525025271e314824418820c2)] [])
theorem t19701_ok : checkTreeNode 11 72 8 [1,2,0,5,0,6,7,4,0,0] [] [] t19701 = true := by
  decide +kernel
def t19700 : CertTree := (.branch false t41075 [(2,t41076),(6,t41077),(8,t41078),(9,t41079)])
theorem t19700_ok : checkTreeNode 11 72 8 [1,2,0,5,7,6,0,4,0,0] [] [] t19700 = true := by
  dsimp only [t19700, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t41075_ok,t41076_ok,t41077_ok,t41078_ok,t41079_ok]
  decide +kernel
def t19699 : CertTree := (.dual 8 [(1,p 0x55529282239cc3452902946),(1,p 0x2a5252447398314a),(2,p 0xa92948739c294a),(1,p 0x5294)] [])
theorem t19699_ok : checkTreeNode 11 72 8 [1,2,7,5,0,6,0,4,0,0] [] [] t19699 = true := by
  decide +kernel
def t19698 : CertTree := (.dual 30 [(1,p 0x2aa94941528e622394834518828c2),(2,p 0x2aa94941520e61e31482c418820c2),(2,p 0x2aa94940f1ce61a29481c318818c2),(1,p 0xa94948739c294a),(9,p 0x5294)] [])
theorem t19698_ok : checkTreeNode 11 72 8 [1,2,0,5,0,6,0,4,0,0] [7] [] t19698 = true := by
  decide +kernel
def t19697 : CertTree := (.branch false t41070 [(2,t41071),(5,t41072),(6,t41073),(8,t41074)])
theorem t19697_ok : checkTreeNode 11 72 8 [1,2,0,5,6,0,0,4,0,7] [] [] t19697 = true := by
  dsimp only [t19697, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t41070_ok,t41071_ok,t41072_ok,t41073_ok,t41074_ok]
  decide +kernel
def t19696 : CertTree := (.conflictDup 3 5 7 9)
theorem t19696_ok : checkTreeNode 11 72 8 [1,2,0,5,6,0,0,4,7,0] [] [] t19696 = true := by
  decide +kernel
def t19695 : CertTree := (.conflictDup 3 5 6 8)
theorem t19695_ok : checkTreeNode 11 72 8 [1,2,0,5,6,0,7,4,0,0] [] [] t19695 = true := by
  decide +kernel
def t19694 : CertTree := (.branch false t41065 [(2,t41066),(6,t41067),(8,t41068),(9,t41069)])
theorem t19694_ok : checkTreeNode 11 72 8 [1,2,0,5,6,7,0,4,0,0] [] [] t19694 = true := by
  dsimp only [t19694, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t41065_ok,t41066_ok,t41067_ok,t41068_ok,t41069_ok]
  decide +kernel
def t19693 : CertTree := (.dual 30 [(1,p 0x55529282aa9062873103186),(2,p 0x2aa9494154473143188),(2,p 0x1554a4a079e318a),(1,p 0x1529291e318c),(9,p 0x5294)] [])
theorem t19693_ok : checkTreeNode 11 72 8 [1,2,7,5,6,0,0,4,0,0] [] [] t19693 = true := by
  decide +kernel
def t19692 : CertTree := (.dual 30 [(1,p 0x2aa949415548314398834518828c2),(2,p 0x2aa94941544731431882c418820c2),(2,p 0x1554a4a079e318a1c318818c2),(1,p 0x1529291e318c),(9,p 0x5294)] [])
theorem t19692_ok : checkTreeNode 11 72 8 [1,2,0,5,6,0,0,4,0,0] [7] [] t19692 = true := by
  decide +kernel
def t7093 : CertTree := (.branch false t19716 [(2,t19717),(4,t19718),(5,t19719),(6,t19720),(8,t19721)])
theorem t7093_ok : checkTreeNode 11 72 7 [1,2,0,5,0,0,0,4,0,6] [] [] t7093 = true := by
  dsimp only [t7093, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t19716_ok,t19717_ok,t19718_ok,t19719_ok,t19720_ok,t19721_ok]
  decide +kernel
def t7092 : CertTree := (.branch false t19710 [(2,t19711),(4,t19712),(5,t19713),(6,t19714),(9,t19715)])
theorem t7092_ok : checkTreeNode 11 72 7 [1,2,0,5,0,0,0,4,6,0] [] [] t7092 = true := by
  dsimp only [t7092, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t19710_ok,t19711_ok,t19712_ok,t19713_ok,t19714_ok,t19715_ok]
  decide +kernel
def t7091 : CertTree := (.branch false t19704 [(2,t19705),(4,t19706),(5,t19707),(8,t19708),(9,t19709)])
theorem t7091_ok : checkTreeNode 11 72 7 [1,2,0,5,0,0,6,4,0,0] [] [] t7091 = true := by
  dsimp only [t7091, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t19704_ok,t19705_ok,t19706_ok,t19707_ok,t19708_ok,t19709_ok]
  decide +kernel
def t7090 : CertTree := (.branch false t19698 [(2,t19699),(4,t19700),(6,t19701),(8,t19702),(9,t19703)])
theorem t7090_ok : checkTreeNode 11 72 7 [1,2,0,5,0,6,0,4,0,0] [] [] t7090 = true := by
  dsimp only [t7090, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t19698_ok,t19699_ok,t19700_ok,t19701_ok,t19702_ok,t19703_ok]
  decide +kernel
def t7089 : CertTree := (.branch false t19692 [(2,t19693),(5,t19694),(6,t19695),(8,t19696),(9,t19697)])
theorem t7089_ok : checkTreeNode 11 72 7 [1,2,0,5,6,0,0,4,0,0] [] [] t7089 = true := by
  dsimp only [t7089, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t19692_ok,t19693_ok,t19694_ok,t19695_ok,t19696_ok,t19697_ok]
  decide +kernel
def t7088 : CertTree := (.dual 8 [(1,p 0xaaa525044f3452902946),(1,p 0x54a4a489e314a),(2,p 0x5494a479a294a),(1,p 0x5294)] [])
theorem t7088_ok : checkTreeNode 11 72 7 [1,2,6,5,0,0,0,4,0,0] [] [] t7088 = true := by
  decide +kernel
def t7087 : CertTree := (.dual 30 [(1,p 0x55529282aaa2394834518828c2),(2,p 0x55529282a89e31482c418820c2),(2,p 0x55529281e79a29481c318818c2),(1,p 0x54a4a479a294a),(9,p 0x5294)] [])
theorem t7087_ok : checkTreeNode 11 72 7 [1,2,0,5,0,0,0,4,0,0] [6] [] t7087 = true := by
  decide +kernel
def t2009 : CertTree := (.branch false t7087 [(2,t7088),(4,t7089),(5,t7090),(6,t7091),(8,t7092),(9,t7093)])
theorem t2009_ok : checkTreeNode 11 72 6 [1,2,0,5,0,0,0,4,0,0] [] [] t2009 = true := by
  dsimp only [t2009, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t7087_ok,t7088_ok,t7089_ok,t7090_ok,t7091_ok,t7092_ok,t7093_ok]
  decide +kernel
end Pure11L72
