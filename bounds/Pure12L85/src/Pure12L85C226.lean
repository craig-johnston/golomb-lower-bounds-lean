import Pure12L85C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000

namespace Pure12L85
open LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge
open LeapsInBounds.Golomb
def t208686 : CertTree := (.conflictDup 4 6 7 9)
theorem t208686_ok : checkTreeNode 12 85 16 [1,6,0,4,12,5,9,15,2,8,3] [] [] t208686 = true := by
  decide +kernel
def t208685 : CertTree := (.conflictDup 0 4 4 7)
theorem t208685_ok : checkTreeNode 12 85 16 [1,6,15,4,12,5,9,0,2,8,3] [] [] t208685 = true := by
  decide +kernel
def t208684 : CertTree := (.dual 48 [(2,p 0xb968389418420a34518828c2),(1,p 0x5c941c420c2c418820c2),(2,p 0x5c841c420c24418820c2),(3,p 0x22420e1c318818c2),(1,p 0x4210)] [])
theorem t208684_ok : checkTreeNode 12 85 16 [1,6,0,4,12,5,9,0,2,8,3] [15] [] t208684 = true := by
  decide +kernel
def t203060 : CertTree := (.branch false t208684 [(2,t208685),(7,t208686)])
theorem t203060_ok : checkTreeNode 12 85 15 [1,6,0,4,12,5,9,0,2,8,3] [] [] t203060 = true := by
  dsimp only [t203060, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t208684_ok,t208685_ok,t208686_ok]
  decide +kernel
def t203059 : CertTree := (.conflictDup 4 6 7 9)
theorem t203059_ok : checkTreeNode 12 85 15 [1,6,0,4,5,11,8,14,2,10,3] [] [] t203059 = true := by
  decide +kernel
def t203058 : CertTree := (.conflictDup 1 4 4 7)
theorem t203058_ok : checkTreeNode 12 85 15 [1,6,14,4,5,11,8,0,2,10,3] [] [] t203058 = true := by
  decide +kernel
def t203057 : CertTree := (.dual 48 [(2,p 0xb968389418420a34518828c2),(1,p 0x5c941c420c2c418820c2),(2,p 0x5c841c420c24418820c2),(3,p 0x22420e1c318818c2),(1,p 0x4210)] [])
theorem t203057_ok : checkTreeNode 12 85 15 [1,6,0,4,5,11,8,0,2,10,3] [14] [] t203057 = true := by
  decide +kernel
def t203056 : CertTree := (.conflictDup 4 6 7 9)
theorem t203056_ok : checkTreeNode 12 85 15 [1,5,0,4,7,9,8,14,2,10,3] [] [] t203056 = true := by
  decide +kernel
def t203055 : CertTree := (.conflictDup 0 4 4 7)
theorem t203055_ok : checkTreeNode 12 85 15 [1,5,14,4,7,9,8,0,2,10,3] [] [] t203055 = true := by
  decide +kernel
def t203054 : CertTree := (.dual 48 [(2,p 0xb968389418420a34518828c2),(1,p 0x5c941c420c2c418820c2),(2,p 0x5c841c420c24418820c2),(3,p 0x22420e1c318818c2),(1,p 0x4210)] [])
theorem t203054_ok : checkTreeNode 12 85 15 [1,5,0,4,7,9,8,0,2,10,3] [14] [] t203054 = true := by
  decide +kernel
def t190059 : CertTree := (.advance 5 7 t203060)
theorem t190059_ok : checkTreeNode 12 85 14 [1,6,0,4,12,5,9,0,2,8,3] [] [] t190059 = true := by
  dsimp only [t190059, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t203060_ok]
  decide +kernel
def t190058 : CertTree := (.branch false t203057 [(2,t203058),(7,t203059)])
theorem t190058_ok : checkTreeNode 12 85 14 [1,6,0,4,5,11,8,0,2,10,3] [] [] t190058 = true := by
  dsimp only [t190058, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t203057_ok,t203058_ok,t203059_ok]
  decide +kernel
def t190057 : CertTree := (.conflictDup 5 7 7 10)
theorem t190057_ok : checkTreeNode 12 85 14 [1,5,0,4,7,9,13,8,2,12,3] [] [] t190057 = true := by
  decide +kernel
def t190056 : CertTree := (.conflictDup 2 4 8 11)
theorem t190056_ok : checkTreeNode 12 85 14 [1,5,13,4,7,9,0,8,2,12,3] [] [] t190056 = true := by
  decide +kernel
def t190055 : CertTree := (.dual 48 [(2,p 0xb92730839439c834518828c2),(1,p 0x4c839839ca2c418820c2),(2,p 0x44839839ca24418820c2),(3,p 0x2239cc1c318818c2),(1,p 0x39ce)] [])
theorem t190055_ok : checkTreeNode 12 85 14 [1,5,0,4,7,9,0,8,2,12,3] [13] [] t190055 = true := by
  decide +kernel
def t190054 : CertTree := (.branch false t203054 [(2,t203055),(7,t203056)])
theorem t190054_ok : checkTreeNode 12 85 14 [1,5,0,4,7,9,8,0,2,10,3] [] [] t190054 = true := by
  dsimp only [t190054, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t203054_ok,t203055_ok,t203056_ok]
  decide +kernel
def t164087 : CertTree := (.conflictDup 5 7 7 9)
theorem t164087_ok : checkTreeNode 12 85 13 [1,6,0,4,0,5,9,12,2,8,3] [] [] t164087 = true := by
  decide +kernel
def t164086 : CertTree := (.advance 8 11 t190059)
theorem t164086_ok : checkTreeNode 12 85 13 [1,6,0,4,12,5,9,0,2,8,3] [] [] t164086 = true := by
  dsimp only [t164086, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t190059_ok]
  decide +kernel
def t164085 : CertTree := (.dual 10001 [(1429,p 0x1525071a3148),(1428,p 0x25081a2948)] [])
theorem t164085_ok : checkTreeNode 12 85 13 [1,6,12,4,0,5,9,0,2,8,3] [] [] t164085 = true := by
  decide +kernel
def t164084 : CertTree := (.dual 48 [(2,p 0x2e5a0e250622394834518828c2),(1,p 0x2e4a0e21061e31482c418820c2),(2,p 0x2e420e21061e314824418820c2),(3,p 0x1121071a29481c318818c2),(1,p 0x8420294a)] [])
theorem t164084_ok : checkTreeNode 12 85 13 [1,6,0,4,0,5,9,0,2,8,3] [12] [] t164084 = true := by
  decide +kernel
def t164083 : CertTree := (.advance 9 11 t190058)
theorem t164083_ok : checkTreeNode 12 85 13 [1,6,0,4,5,11,8,0,2,10,3] [] [] t164083 = true := by
  dsimp only [t164083, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t190058_ok]
  decide +kernel
def t164082 : CertTree := (.dual 10002 [(714,p 0x22394834418820c2),(715,p 0x1e314824418820c2)] [])
theorem t164082_ok : checkTreeNode 12 85 13 [1,5,0,4,0,9,7,12,2,8,3] [] [] t164082 = true := by
  decide +kernel
def t164081 : CertTree := (.conflictDup 3 5 5 7)
theorem t164081_ok : checkTreeNode 12 85 13 [1,5,0,4,12,9,7,0,2,8,3] [] [] t164081 = true := by
  decide +kernel
def t164080 : CertTree := (.conflictDup 2 4 5 7)
theorem t164080_ok : checkTreeNode 12 85 13 [1,5,12,4,0,9,7,0,2,8,3] [] [] t164080 = true := by
  decide +kernel
def t164079 : CertTree := (.dual 48 [(2,p 0x2e5a0e250622394834518828c2),(1,p 0x2e4a0e21061e31482c418820c2),(2,p 0x2e420e21061e314824418820c2),(3,p 0x1121071a29481c318818c2),(1,p 0x8420294a)] [])
theorem t164079_ok : checkTreeNode 12 85 13 [1,5,0,4,0,9,7,0,2,8,3] [12] [] t164079 = true := by
  decide +kernel
def t164078 : CertTree := (.dual 10003 [(357,p 0x2231482c418820c2),(1072,p 0x1e31482c418820c2),(357,p 0x314a),(357,p 0x294a)] [])
theorem t164078_ok : checkTreeNode 12 85 13 [1,5,0,4,0,7,9,12,2,8,3] [] [] t164078 = true := by
  decide +kernel
def t164077 : CertTree := (.conflictDup 3 5 5 7)
theorem t164077_ok : checkTreeNode 12 85 13 [1,5,0,4,12,7,9,0,2,8,3] [] [] t164077 = true := by
  decide +kernel
def t164076 : CertTree := (.conflictDup 2 4 5 7)
theorem t164076_ok : checkTreeNode 12 85 13 [1,5,12,4,0,7,9,0,2,8,3] [] [] t164076 = true := by
  decide +kernel
def t164075 : CertTree := (.dual 48 [(2,p 0x2e5a0e250622394834518828c2),(1,p 0x2e4a0e21061e31482c418820c2),(2,p 0x2e420e21061e314824418820c2),(3,p 0x1121071a29481c318818c2),(1,p 0x8420294a)] [])
theorem t164075_ok : checkTreeNode 12 85 13 [1,5,0,4,0,7,9,0,2,8,3] [12] [] t164075 = true := by
  decide +kernel
def t164074 : CertTree := (.branch false t190055 [(2,t190056),(6,t190057)])
theorem t164074_ok : checkTreeNode 12 85 13 [1,5,0,4,7,9,0,8,2,12,3] [] [] t164074 = true := by
  dsimp only [t164074, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t190055_ok,t190056_ok,t190057_ok]
  decide +kernel
def t164073 : CertTree := (.conflictDup 3 6 6 8)
theorem t164073_ok : checkTreeNode 12 85 13 [1,5,0,4,7,9,12,8,2,0,3] [] [] t164073 = true := by
  decide +kernel
def t164072 : CertTree := (.conflictDup 2 4 4 6)
theorem t164072_ok : checkTreeNode 12 85 13 [1,5,12,4,7,9,0,8,2,0,3] [] [] t164072 = true := by
  decide +kernel
def t164071 : CertTree := (.dual 48 [(2,p 0xb96a48b520b92730839439c834518828c2),(1,p 0x5cb5245a904c839839ca2c418820c2),(2,p 0x5cb5245a9044839839ca24418820c2),(3,p 0x172d492239cc1c318818c2),(1,p 0xb52839ce)] [])
theorem t164071_ok : checkTreeNode 12 85 13 [1,5,0,4,7,9,0,8,2,0,3] [12] [] t164071 = true := by
  decide +kernel
def t164070 : CertTree := (.advance 9 11 t190054)
theorem t164070_ok : checkTreeNode 12 85 13 [1,5,0,4,7,9,8,0,2,10,3] [] [] t164070 = true := by
  dsimp only [t164070, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t190054_ok]
  decide +kernel
def t126634 : CertTree := (.branch false t164084 [(2,t164085),(4,t164086),(7,t164087)])
theorem t126634_ok : checkTreeNode 12 85 12 [1,6,0,4,0,5,9,0,2,8,3] [] [] t126634 = true := by
  dsimp only [t126634, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t164084_ok,t164085_ok,t164086_ok,t164087_ok]
  decide +kernel
def t126633 : CertTree := (.conflictDup 7 9 9 11)
theorem t126633_ok : checkTreeNode 12 85 12 [1,6,0,4,5,0,8,11,2,10,3] [] [] t126633 = true := by
  decide +kernel
def t126632 : CertTree := (.advance 8 10 t164083)
theorem t126632_ok : checkTreeNode 12 85 12 [1,6,0,4,5,11,8,0,2,10,3] [] [] t126632 = true := by
  dsimp only [t126632, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t164083_ok]
  decide +kernel
def t126631 : CertTree := (.conflictDup 2 4 8 11)
theorem t126631_ok : checkTreeNode 12 85 12 [1,6,11,4,5,0,8,0,2,10,3] [] [] t126631 = true := by
  decide +kernel
def t126630 : CertTree := (.dual 48 [(2,p 0x2e5a0e4c8314398834518828c2),(1,p 0x2e4a0e44731431882c418820c2),(2,p 0x2e420e447314318824418820c2),(3,p 0x1121071e318a1c318818c2),(1,p 0x8420318c)] [])
theorem t126630_ok : checkTreeNode 12 85 12 [1,6,0,4,5,0,8,0,2,10,3] [11] [] t126630 = true := by
  decide +kernel
def t126629 : CertTree := (.branch false t164079 [(2,t164080),(4,t164081),(7,t164082)])
theorem t126629_ok : checkTreeNode 12 85 12 [1,5,0,4,0,9,7,0,2,8,3] [] [] t126629 = true := by
  dsimp only [t126629, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t164079_ok,t164080_ok,t164081_ok,t164082_ok]
  decide +kernel
def t126628 : CertTree := (.branch false t164075 [(2,t164076),(4,t164077),(7,t164078)])
theorem t126628_ok : checkTreeNode 12 85 12 [1,5,0,4,0,7,9,0,2,8,3] [] [] t126628 = true := by
  dsimp only [t126628, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t164075_ok,t164076_ok,t164077_ok,t164078_ok]
  decide +kernel
def t126627 : CertTree := (.conflictDup 4 6 8 11)
theorem t126627_ok : checkTreeNode 12 85 12 [1,5,0,4,9,7,0,8,2,11,3] [] [] t126627 = true := by
  decide +kernel
def t126626 : CertTree := (.dual 48 [(2,p 0xb96a48b5205a8e34518828c2),(1,p 0x5cb5245a902c418820c2),(2,p 0x5cb5245a9024418820c2),(3,p 0x2e5a921c318818c2),(1,p 0x5a94)] [])
theorem t126626_ok : checkTreeNode 12 85 12 [1,5,0,4,9,7,11,8,2,0,3] [] [] t126626 = true := by
  decide +kernel
def t126625 : CertTree := (.conflictDup 1 3 4 6)
theorem t126625_ok : checkTreeNode 12 85 12 [1,5,11,4,9,7,0,8,2,0,3] [] [] t126625 = true := by
  decide +kernel
def t126624 : CertTree := (.dual 48 [(2,p 0xb96a48b520b92730839439c834518828c2),(1,p 0x5cb5245a904c839839ca2c418820c2),(2,p 0x5cb5245a9044839839ca24418820c2),(3,p 0x172d492239cc1c318818c2),(1,p 0xb52839ce)] [])
theorem t126624_ok : checkTreeNode 12 85 12 [1,5,0,4,9,7,0,8,2,0,3] [11] [] t126624 = true := by
  decide +kernel
def t126623 : CertTree := (.branch false t164071 [(2,t164072),(6,t164073),(9,t164074)])
theorem t126623_ok : checkTreeNode 12 85 12 [1,5,0,4,7,9,0,8,2,0,3] [] [] t126623 = true := by
  dsimp only [t126623, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t164071_ok,t164072_ok,t164073_ok,t164074_ok]
  decide +kernel
def t126622 : CertTree := (.advance 8 10 t164070)
theorem t126622_ok : checkTreeNode 12 85 12 [1,5,0,4,7,9,8,0,2,10,3] [] [] t126622 = true := by
  dsimp only [t126622, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t164070_ok]
  decide +kernel
def t89773 : CertTree := (.advance 9 11 t126634)
theorem t89773_ok : checkTreeNode 12 85 11 [1,6,0,4,0,5,9,0,2,8,3] [] [] t89773 = true := by
  dsimp only [t89773, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t126634_ok]
  decide +kernel
def t89772 : CertTree := (.conflictDup 7 9 9 11)
theorem t89772_ok : checkTreeNode 12 85 11 [1,6,0,4,0,5,8,10,2,9,3] [] [] t89772 = true := by
  decide +kernel
def t89771 : CertTree := (.conflictDup 3 5 8 11)
theorem t89771_ok : checkTreeNode 12 85 11 [1,6,0,4,10,5,8,0,2,9,3] [] [] t89771 = true := by
  decide +kernel
def t89770 : CertTree := (.conflictDup 2 4 8 11)
theorem t89770_ok : checkTreeNode 12 85 11 [1,6,10,4,0,5,8,0,2,9,3] [] [] t89770 = true := by
  decide +kernel
def t89769 : CertTree := (.dual 48 [(2,p 0x2e5a0e250622394834518828c2),(1,p 0x2e4a0e21061e31482c418820c2),(2,p 0x2e420e21061e314824418820c2),(3,p 0x1121071a29481c318818c2),(1,p 0x8420294a)] [])
theorem t89769_ok : checkTreeNode 12 85 11 [1,6,0,4,0,5,8,0,2,9,3] [10] [] t89769 = true := by
  decide +kernel
def t89768 : CertTree := (.branch false t126630 [(2,t126631),(5,t126632),(7,t126633)])
theorem t89768_ok : checkTreeNode 12 85 11 [1,6,0,4,5,0,8,0,2,10,3] [] [] t89768 = true := by
  dsimp only [t89768, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t126630_ok,t126631_ok,t126632_ok,t126633_ok]
  decide +kernel
def t89767 : CertTree := (.dual 20 [(1,p 0xb96a48b5205a8e4c931439882c518828c2),(1,p 0x5cb5245a9044731431882c418820c2),(1,p 0x5cb5245a903c6314318824318818c2)] [])
theorem t89767_ok : checkTreeNode 12 85 11 [1,6,0,4,5,0,8,10,2,0,3] [] [] t89767 = true := by
  decide +kernel
def t89766 : CertTree := (.dual 10003 [(769,p 0x5cb524b968389418420a34518828c2),(257,p 0x172d492e4a0e2c518828c2)] [])
theorem t89766_ok : checkTreeNode 12 85 11 [1,6,0,4,5,10,8,0,2,0,3] [] [] t89766 = true := by
  decide +kernel
def t89765 : CertTree := (.dual 48 [(2,p 0x2e5a925cb41c99062873103186),(1,p 0x172d492e4a0e4473143188),(2,p 0x172d492e420e4473143188),(3,p 0xb96a49121071e318a),(1,p 0x16a508420318c)] [])
theorem t89765_ok : checkTreeNode 12 85 11 [1,6,10,4,5,0,8,0,2,0,3] [] [] t89765 = true := by
  decide +kernel
def t89764 : CertTree := (.dual 48 [(2,p 0x172d492e5a0e4c8314398834518828c2),(1,p 0x172d492e4a0e44731431882c418820c2),(2,p 0x172d492e420e447314318824418820c2),(3,p 0xb96a49121071e318a1c318818c2),(1,p 0x16a508420318c)] [])
theorem t89764_ok : checkTreeNode 12 85 11 [1,6,0,4,5,0,8,0,2,0,3] [10] [] t89764 = true := by
  decide +kernel
def t89763 : CertTree := (.advance 9 11 t126629)
theorem t89763_ok : checkTreeNode 12 85 11 [1,5,0,4,0,9,7,0,2,8,3] [] [] t89763 = true := by
  dsimp only [t89763, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t126629_ok]
  decide +kernel
def t89762 : CertTree := (.conflictDup 7 9 9 11)
theorem t89762_ok : checkTreeNode 12 85 11 [1,5,0,4,0,8,7,10,2,9,3] [] [] t89762 = true := by
  decide +kernel
def t89761 : CertTree := (.conflictDup 3 5 8 11)
theorem t89761_ok : checkTreeNode 12 85 11 [1,5,0,4,10,8,7,0,2,9,3] [] [] t89761 = true := by
  decide +kernel
def t89760 : CertTree := (.conflictDup 2 4 8 11)
theorem t89760_ok : checkTreeNode 12 85 11 [1,5,10,4,0,8,7,0,2,9,3] [] [] t89760 = true := by
  decide +kernel
def t89759 : CertTree := (.dual 48 [(2,p 0x2e5a0e250622394834518828c2),(1,p 0x2e4a0e21061e31482c418820c2),(2,p 0x2e420e21061e314824418820c2),(3,p 0x1121071a29481c318818c2),(1,p 0x8420294a)] [])
theorem t89759_ok : checkTreeNode 12 85 11 [1,5,0,4,0,8,7,0,2,9,3] [10] [] t89759 = true := by
  decide +kernel
def t89758 : CertTree := (.conflictDup 3 5 9 11)
theorem t89758_ok : checkTreeNode 12 85 11 [1,5,0,4,9,8,7,0,2,10,3] [] [] t89758 = true := by
  decide +kernel
def t89757 : CertTree := (.conflictDup 4 6 6 8)
theorem t89757_ok : checkTreeNode 12 85 11 [1,5,0,4,9,8,7,10,2,0,3] [] [] t89757 = true := by
  decide +kernel
def t89756 : CertTree := (.conflictDup 1 3 5 7)
theorem t89756_ok : checkTreeNode 12 85 11 [1,5,10,4,9,8,7,0,2,0,3] [] [] t89756 = true := by
  decide +kernel
def t89755 : CertTree := (.dual 48 [(2,p 0x5cb524b968389418420a34518828c2),(1,p 0x2e5a925c941c420c2c418820c2),(2,p 0x2e5a925c841c420c24418820c2),(3,p 0x172d4922420e1c318818c2),(1,p 0xb5284210)] [])
theorem t89755_ok : checkTreeNode 12 85 11 [1,5,0,4,9,8,7,0,2,0,3] [10] [] t89755 = true := by
  decide +kernel
def t89754 : CertTree := (.conflictDup 3 5 8 10)
theorem t89754_ok : checkTreeNode 12 85 11 [1,5,0,4,8,9,7,0,2,10,3] [] [] t89754 = true := by
  decide +kernel
def t89753 : CertTree := (.conflictDup 3 5 7 9)
theorem t89753_ok : checkTreeNode 12 85 11 [1,5,0,4,8,9,7,10,2,0,3] [] [] t89753 = true := by
  decide +kernel
def t89752 : CertTree := (.conflictDup 0 3 5 7)
theorem t89752_ok : checkTreeNode 12 85 11 [1,5,10,4,8,9,7,0,2,0,3] [] [] t89752 = true := by
  decide +kernel
def t89751 : CertTree := (.dual 48 [(2,p 0x5cb524b968389418420a34518828c2),(1,p 0x2e5a925c941c420c2c418820c2),(2,p 0x2e5a925c841c420c24418820c2),(3,p 0x172d4922420e1c318818c2),(1,p 0xb5284210)] [])
theorem t89751_ok : checkTreeNode 12 85 11 [1,5,0,4,8,9,7,0,2,0,3] [10] [] t89751 = true := by
  decide +kernel
def t89750 : CertTree := (.advance 9 11 t126628)
theorem t89750_ok : checkTreeNode 12 85 11 [1,5,0,4,0,7,9,0,2,8,3] [] [] t89750 = true := by
  dsimp only [t89750, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t126628_ok]
  decide +kernel
def t89749 : CertTree := (.branch false t126624 [(2,t126625),(6,t126626),(9,t126627)])
theorem t89749_ok : checkTreeNode 12 85 11 [1,5,0,4,9,7,0,8,2,0,3] [] [] t89749 = true := by
  dsimp only [t89749, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t126624_ok,t126625_ok,t126626_ok,t126627_ok]
  decide +kernel
def t89748 : CertTree := (.conflictDup 7 9 9 11)
theorem t89748_ok : checkTreeNode 12 85 11 [1,5,0,4,0,7,8,10,2,9,3] [] [] t89748 = true := by
  decide +kernel
def t89747 : CertTree := (.conflictDup 3 5 8 11)
theorem t89747_ok : checkTreeNode 12 85 11 [1,5,0,4,10,7,8,0,2,9,3] [] [] t89747 = true := by
  decide +kernel
def t89746 : CertTree := (.conflictDup 2 4 8 11)
theorem t89746_ok : checkTreeNode 12 85 11 [1,5,10,4,0,7,8,0,2,9,3] [] [] t89746 = true := by
  decide +kernel
def t89745 : CertTree := (.dual 48 [(2,p 0x2e5a0e250622394834518828c2),(1,p 0x2e4a0e21061e31482c418820c2),(2,p 0x2e420e21061e314824418820c2),(3,p 0x1121071a29481c318818c2),(1,p 0x8420294a)] [])
theorem t89745_ok : checkTreeNode 12 85 11 [1,5,0,4,0,7,8,0,2,9,3] [10] [] t89745 = true := by
  decide +kernel
def t89744 : CertTree := (.conflictDup 3 5 9 11)
theorem t89744_ok : checkTreeNode 12 85 11 [1,5,0,4,9,7,8,0,2,10,3] [] [] t89744 = true := by
  decide +kernel
def t89743 : CertTree := (.conflictDup 3 6 6 9)
theorem t89743_ok : checkTreeNode 12 85 11 [1,5,0,4,9,7,8,10,2,0,3] [] [] t89743 = true := by
  decide +kernel
def t89742 : CertTree := (.conflictDup 1 3 5 7)
theorem t89742_ok : checkTreeNode 12 85 11 [1,5,10,4,9,7,8,0,2,0,3] [] [] t89742 = true := by
  decide +kernel
def t89741 : CertTree := (.dual 48 [(2,p 0x5cb524b968389418420a34518828c2),(1,p 0x2e5a925c941c420c2c418820c2),(2,p 0x2e5a925c841c420c24418820c2),(3,p 0x172d4922420e1c318818c2),(1,p 0xb5284210)] [])
theorem t89741_ok : checkTreeNode 12 85 11 [1,5,0,4,9,7,8,0,2,0,3] [10] [] t89741 = true := by
  decide +kernel
def t89740 : CertTree := (.conflictDup 4 6 8 11)
theorem t89740_ok : checkTreeNode 12 85 11 [1,5,0,4,8,7,0,9,2,10,3] [] [] t89740 = true := by
  decide +kernel
def t89739 : CertTree := (.conflictDup 3 6 6 8)
theorem t89739_ok : checkTreeNode 12 85 11 [1,5,0,4,8,7,10,9,2,0,3] [] [] t89739 = true := by
  decide +kernel
def t89738 : CertTree := (.conflictDup 1 3 4 6)
theorem t89738_ok : checkTreeNode 12 85 11 [1,5,10,4,8,7,0,9,2,0,3] [] [] t89738 = true := by
  decide +kernel
def t89737 : CertTree := (.dual 48 [(2,p 0xb96a48b520b92730839439c834518828c2),(1,p 0x5cb5245a904c839839ca2c418820c2),(2,p 0x5cb5245a9044839839ca24418820c2),(3,p 0x172d492239cc1c318818c2),(1,p 0xb52839ce)] [])
theorem t89737_ok : checkTreeNode 12 85 11 [1,5,0,4,8,7,0,9,2,0,3] [10] [] t89737 = true := by
  decide +kernel
def t89736 : CertTree := (.conflictDup 4 6 8 11)
theorem t89736_ok : checkTreeNode 12 85 11 [1,5,0,4,8,7,9,0,2,10,3] [] [] t89736 = true := by
  decide +kernel
def t89735 : CertTree := (.conflictDup 3 5 7 9)
theorem t89735_ok : checkTreeNode 12 85 11 [1,5,0,4,8,7,9,10,2,0,3] [] [] t89735 = true := by
  decide +kernel
def t89734 : CertTree := (.conflictDup 0 3 5 7)
theorem t89734_ok : checkTreeNode 12 85 11 [1,5,10,4,8,7,9,0,2,0,3] [] [] t89734 = true := by
  decide +kernel
def t89733 : CertTree := (.dual 48 [(2,p 0x5cb524b968389418420a34518828c2),(1,p 0x2e5a925c941c420c2c418820c2),(2,p 0x2e5a925c841c420c24418820c2),(3,p 0x172d4922420e1c318818c2),(1,p 0xb5284210)] [])
theorem t89733_ok : checkTreeNode 12 85 11 [1,5,0,4,8,7,9,0,2,0,3] [10] [] t89733 = true := by
  decide +kernel
def t89732 : CertTree := (.advance 3 5 t126623)
theorem t89732_ok : checkTreeNode 12 85 11 [1,5,0,4,7,9,0,8,2,0,3] [] [] t89732 = true := by
  dsimp only [t89732, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t126623_ok]
  decide +kernel
def t89731 : CertTree := (.advance 3 5 t126622)
theorem t89731_ok : checkTreeNode 12 85 11 [1,5,0,4,7,9,8,0,2,10,3] [] [] t89731 = true := by
  dsimp only [t89731, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t126622_ok]
  decide +kernel
def t89730 : CertTree := (.conflictDup 3 6 6 9)
theorem t89730_ok : checkTreeNode 12 85 11 [1,5,0,4,7,9,8,10,2,0,3] [] [] t89730 = true := by
  decide +kernel
def t89729 : CertTree := (.conflictDup 0 3 4 6)
theorem t89729_ok : checkTreeNode 12 85 11 [1,5,10,4,7,9,8,0,2,0,3] [] [] t89729 = true := by
  decide +kernel
def t89728 : CertTree := (.dual 48 [(2,p 0x5cb524b968389418420a34518828c2),(1,p 0x2e5a925c941c420c2c418820c2),(2,p 0x2e5a925c841c420c24418820c2),(3,p 0x172d4922420e1c318818c2),(1,p 0xb5284210)] [])
theorem t89728_ok : checkTreeNode 12 85 11 [1,5,0,4,7,9,8,0,2,0,3] [10] [] t89728 = true := by
  decide +kernel
def t89727 : CertTree := (.conflictDup 4 6 8 11)
theorem t89727_ok : checkTreeNode 12 85 11 [1,5,0,4,7,8,9,0,2,10,3] [] [] t89727 = true := by
  decide +kernel
def t89726 : CertTree := (.conflictDup 3 6 6 8)
theorem t89726_ok : checkTreeNode 12 85 11 [1,5,0,4,7,8,9,10,2,0,3] [] [] t89726 = true := by
  decide +kernel
def t89725 : CertTree := (.conflictDup 1 3 4 6)
theorem t89725_ok : checkTreeNode 12 85 11 [1,5,10,4,7,8,9,0,2,0,3] [] [] t89725 = true := by
  decide +kernel
def t89724 : CertTree := (.dual 48 [(2,p 0x5cb524b968389418420a34518828c2),(1,p 0x2e5a925c941c420c2c418820c2),(2,p 0x2e5a925c841c420c24418820c2),(3,p 0x172d4922420e1c318818c2),(1,p 0xb5284210)] [])
theorem t89724_ok : checkTreeNode 12 85 11 [1,5,0,4,7,8,9,0,2,0,3] [10] [] t89724 = true := by
  decide +kernel
def t53950 : CertTree := (.conflictDup 5 7 8 10)
theorem t53950_ok : checkTreeNode 12 85 10 [1,7,0,4,0,5,6,0,2,9,3] [] [] t53950 = true := by
  decide +kernel
def t53949 : CertTree := (.conflictDup 5 7 7 9)
theorem t53949_ok : checkTreeNode 12 85 10 [1,7,0,4,0,5,6,9,2,0,3] [] [] t53949 = true := by
  decide +kernel
def t53948 : CertTree := (.dual 10005 [(667,p 0xb96a4972d0716830941442083c718838c2),(3333,p 0x5294)] [])
theorem t53948_ok : checkTreeNode 12 85 10 [1,7,0,4,9,5,6,0,2,0,3] [] [] t53948 = true := by
  decide +kernel
def t53947 : CertTree := (.dual 4 [(1,p 0xb96a49325071e2948)] [])
theorem t53947_ok : checkTreeNode 12 85 10 [1,7,9,4,0,5,6,0,2,0,3] [] [] t53947 = true := by
  decide +kernel
def t53946 : CertTree := (.dual 48 [(2,p 0x172d492e5a0e250622394834518828c2),(1,p 0x172d492e4a0e21061e31482c418820c2),(2,p 0x172d492e420e21061e314824418820c2),(3,p 0xb96a49121071a29481c318818c2),(1,p 0x16a508420294a)] [])
theorem t53946_ok : checkTreeNode 12 85 10 [1,7,0,4,0,5,6,0,2,0,3] [9] [] t53946 = true := by
  decide +kernel
def t53945 : CertTree := (.conflictDup 7 9 9 11)
theorem t53945_ok : checkTreeNode 12 85 10 [1,6,0,4,0,5,0,9,2,8,3] [] [] t53945 = true := by
  decide +kernel
def t53944 : CertTree := (.advance 8 10 t89773)
theorem t53944_ok : checkTreeNode 12 85 10 [1,6,0,4,0,5,9,0,2,8,3] [] [] t53944 = true := by
  dsimp only [t53944, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t89773_ok]
  decide +kernel
def t53943 : CertTree := (.conflictDup 3 5 8 11)
theorem t53943_ok : checkTreeNode 12 85 10 [1,6,0,4,9,5,0,0,2,8,3] [] [] t53943 = true := by
  decide +kernel
def t53942 : CertTree := (.conflictDup 2 4 8 11)
theorem t53942_ok : checkTreeNode 12 85 10 [1,6,9,4,0,5,0,0,2,8,3] [] [] t53942 = true := by
  decide +kernel
def t53941 : CertTree := (.dual 48 [(2,p 0x5d724e622394834518828c2),(1,p 0x5d320e61e31482c418820c2),(2,p 0x5d120e61e314824418820c2),(3,p 0x4511ce61a29481c318818c2),(1,p 0x44739c294a)] [])
theorem t53941_ok : checkTreeNode 12 85 10 [1,6,0,4,0,5,0,0,2,8,3] [9] [] t53941 = true := by
  decide +kernel
def t53940 : CertTree := (.branch false t89769 [(2,t89770),(4,t89771),(7,t89772)])
theorem t53940_ok : checkTreeNode 12 85 10 [1,6,0,4,0,5,8,0,2,9,3] [] [] t53940 = true := by
  dsimp only [t53940, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t89769_ok,t89770_ok,t89771_ok,t89772_ok]
  decide +kernel
def t53939 : CertTree := (.dual 48 [(2,p 0x5cb5245a902d4722394834518828c2),(1,p 0x2e5a922d481e31482c418820c2),(2,p 0x2e5a922d481e314824418820c2),(3,p 0x172d491a29481c318818c2),(1,p 0xb528294a)] [])
theorem t53939_ok : checkTreeNode 12 85 10 [1,6,0,4,0,5,8,9,2,0,3] [] [] t53939 = true := by
  decide +kernel
def t53938 : CertTree := (.conflictDup 3 5 5 7)
theorem t53938_ok : checkTreeNode 12 85 10 [1,6,0,4,9,5,8,0,2,0,3] [] [] t53938 = true := by
  decide +kernel
def t53937 : CertTree := (.conflictDup 2 4 5 7)
theorem t53937_ok : checkTreeNode 12 85 10 [1,6,9,4,0,5,8,0,2,0,3] [] [] t53937 = true := by
  decide +kernel
def t53936 : CertTree := (.dual 48 [(2,p 0x172d492e5a0e250622394834518828c2),(1,p 0x172d492e4a0e21061e31482c418820c2),(2,p 0x172d492e420e21061e314824418820c2),(3,p 0xb96a49121071a29481c318818c2),(1,p 0x16a508420294a)] [])
theorem t53936_ok : checkTreeNode 12 85 10 [1,6,0,4,0,5,8,0,2,0,3] [9] [] t53936 = true := by
  decide +kernel
def t53935 : CertTree := (.branch false t89764 [(2,t89765),(5,t89766),(7,t89767),(9,t89768)])
theorem t53935_ok : checkTreeNode 12 85 10 [1,6,0,4,5,0,8,0,2,0,3] [] [] t53935 = true := by
  dsimp only [t53935, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t89764_ok,t89765_ok,t89766_ok,t89767_ok,t89768_ok]
  decide +kernel
def t53934 : CertTree := (.conflictDup 7 9 9 11)
theorem t53934_ok : checkTreeNode 12 85 10 [1,5,0,4,0,0,7,9,2,8,3] [] [] t53934 = true := by
  decide +kernel
def t53933 : CertTree := (.advance 8 10 t89763)
theorem t53933_ok : checkTreeNode 12 85 10 [1,5,0,4,0,9,7,0,2,8,3] [] [] t53933 = true := by
  dsimp only [t53933, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t89763_ok]
  decide +kernel
def t53932 : CertTree := (.conflictDup 3 5 8 11)
theorem t53932_ok : checkTreeNode 12 85 10 [1,5,0,4,9,0,7,0,2,8,3] [] [] t53932 = true := by
  decide +kernel
def t53931 : CertTree := (.conflictDup 2 4 8 11)
theorem t53931_ok : checkTreeNode 12 85 10 [1,5,9,4,0,0,7,0,2,8,3] [] [] t53931 = true := by
  decide +kernel
def t53930 : CertTree := (.dual 48 [(2,p 0x5cb41c9a2394834518828c2),(1,p 0x5c941c89e31482c418820c2),(2,p 0x5c841c89e314824418820c2),(3,p 0x44841c79a29481c318818c2),(1,p 0x21081a294a)] [])
theorem t53930_ok : checkTreeNode 12 85 10 [1,5,0,4,0,0,7,0,2,8,3] [9] [] t53930 = true := by
  decide +kernel
def t53929 : CertTree := (.branch false t89759 [(2,t89760),(4,t89761),(7,t89762)])
theorem t53929_ok : checkTreeNode 12 85 10 [1,5,0,4,0,8,7,0,2,9,3] [] [] t53929 = true := by
  dsimp only [t53929, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t89759_ok,t89760_ok,t89761_ok,t89762_ok]
  decide +kernel
def t53928 : CertTree := (.dual 9999 [(30,p 0xb96a48b5205a8e2d462e414844818840c2),(149,p 0xb96a48b5205a8e2d462e414834618830c2),(29,p 0xb96a48b5205a8e2d462a414834618830c2),(1151,p 0x2e5a922d481e314824418820c2),(139,p 0xb528314a1c318818c2),(139,p 0xb528314a)] [])
theorem t53928_ok : checkTreeNode 12 85 10 [1,5,0,4,0,8,7,9,2,0,3] [] [] t53928 = true := by
  decide +kernel
def t53927 : CertTree := (.branch false t89755 [(2,t89756),(7,t89757),(9,t89758)])
theorem t53927_ok : checkTreeNode 12 85 10 [1,5,0,4,9,8,7,0,2,0,3] [] [] t53927 = true := by
  dsimp only [t53927, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t89755_ok,t89756_ok,t89757_ok,t89758_ok]
  decide +kernel
def t53926 : CertTree := (.conflictDup 0 3 5 7)
theorem t53926_ok : checkTreeNode 12 85 10 [1,5,9,4,0,8,7,0,2,0,3] [] [] t53926 = true := by
  decide +kernel
def t53925 : CertTree := (.dual 48 [(2,p 0x172d492e5a0e250622394834518828c2),(1,p 0x172d492e4a0e21061e31482c418820c2),(2,p 0x172d492e420e21061e314824418820c2),(3,p 0xb96a49121071a29481c318818c2),(1,p 0x16a508420294a)] [])
theorem t53925_ok : checkTreeNode 12 85 10 [1,5,0,4,0,8,7,0,2,0,3] [9] [] t53925 = true := by
  decide +kernel
def t53924 : CertTree := (.conflictDup 3 5 9 11)
theorem t53924_ok : checkTreeNode 12 85 10 [1,5,0,4,8,0,7,0,2,9,3] [] [] t53924 = true := by
  decide +kernel
def t53923 : CertTree := (.dual 9999 [(833,p 0xb96a48b5205a8e4c931439882c518828c2),(278,p 0xb96a48b5205a8e44731431882c518828c2),(370,p 0x2e5292)] [])
theorem t53923_ok : checkTreeNode 12 85 10 [1,5,0,4,8,0,7,9,2,0,3] [] [] t53923 = true := by
  decide +kernel
def t53922 : CertTree := (.branch false t89751 [(2,t89752),(7,t89753),(9,t89754)])
theorem t53922_ok : checkTreeNode 12 85 10 [1,5,0,4,8,9,7,0,2,0,3] [] [] t53922 = true := by
  dsimp only [t53922, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t89751_ok,t89752_ok,t89753_ok,t89754_ok]
  decide +kernel
def t53921 : CertTree := (.dual 48 [(2,p 0x2e5a925cb41c99062873103186),(1,p 0x172d492e4a0e4473143188),(2,p 0x172d492e420e4473143188),(3,p 0xb96a49121071e318a),(1,p 0x16a508420318c)] [])
theorem t53921_ok : checkTreeNode 12 85 10 [1,5,9,4,8,0,7,0,2,0,3] [] [] t53921 = true := by
  decide +kernel
def t53920 : CertTree := (.dual 48 [(2,p 0x172d492e5a0e4c8314398834518828c2),(1,p 0x172d492e4a0e44731431882c418820c2),(2,p 0x172d492e420e447314318824418820c2),(3,p 0xb96a49121071e318a1c318818c2),(1,p 0x16a508420318c)] [])
theorem t53920_ok : checkTreeNode 12 85 10 [1,5,0,4,8,0,7,0,2,0,3] [9] [] t53920 = true := by
  decide +kernel
def t53919 : CertTree := (.conflictDup 7 9 9 11)
theorem t53919_ok : checkTreeNode 12 85 10 [1,5,0,4,0,7,0,9,2,8,3] [] [] t53919 = true := by
  decide +kernel
def t53918 : CertTree := (.advance 8 10 t89750)
theorem t53918_ok : checkTreeNode 12 85 10 [1,5,0,4,0,7,9,0,2,8,3] [] [] t53918 = true := by
  dsimp only [t53918, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t89750_ok]
  decide +kernel
def t53917 : CertTree := (.conflictDup 3 5 8 11)
theorem t53917_ok : checkTreeNode 12 85 10 [1,5,0,4,9,7,0,0,2,8,3] [] [] t53917 = true := by
  decide +kernel
def t53916 : CertTree := (.conflictDup 2 4 8 11)
theorem t53916_ok : checkTreeNode 12 85 10 [1,5,9,4,0,7,0,0,2,8,3] [] [] t53916 = true := by
  decide +kernel
def t53915 : CertTree := (.dual 48 [(2,p 0x5d724e622394834518828c2),(1,p 0x5d320e61e31482c418820c2),(2,p 0x5d120e61e314824418820c2),(3,p 0x4511ce61a29481c318818c2),(1,p 0x44739c294a)] [])
theorem t53915_ok : checkTreeNode 12 85 10 [1,5,0,4,0,7,0,0,2,8,3] [9] [] t53915 = true := by
  decide +kernel
def t53914 : CertTree := (.dual 10 [(1,p 0x1320e61a314824418820c2),(1,p 0x1320e61a314824318818c2),(2,p 0x294a)] [])
theorem t53914_ok : checkTreeNode 12 85 10 [1,5,0,4,0,7,0,8,2,9,3] [] [] t53914 = true := by
  decide +kernel
def t53913 : CertTree := (.dual 9999 [(30,p 0xb96a48b5205a8e2d462e414844818840c2),(149,p 0xb96a48b5205a8e2d462e414834618830c2),(29,p 0xb96a48b5205a8e2d462a414834618830c2),(1151,p 0x2e5a922d481e314824418820c2),(139,p 0xb528314a1c318818c2),(139,p 0xb528314a)] [])
theorem t53913_ok : checkTreeNode 12 85 10 [1,5,0,4,0,7,9,8,2,0,3] [] [] t53913 = true := by
  decide +kernel
def t53912 : CertTree := (.advance 7 9 t89749)
theorem t53912_ok : checkTreeNode 12 85 10 [1,5,0,4,9,7,0,8,2,0,3] [] [] t53912 = true := by
  dsimp only [t53912, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t89749_ok]
  decide +kernel
def t53911 : CertTree := (.dual 48 [(2,p 0xb96a48b520b9273111ca40c51852882942),(1,p 0x2e5a922d482641cc3c62902946),(2,p 0x172d4916a41120e61e3148),(3,p 0xb96a4911ce61a2948),(1,p 0x16a50739c294a)] [])
theorem t53911_ok : checkTreeNode 12 85 10 [1,5,9,4,0,7,0,8,2,0,3] [] [] t53911 = true := by
  decide +kernel
def t53910 : CertTree := (.dual 48 [(2,p 0x172d4916a41724e622394834518828c2),(1,p 0x172d4916a41320e61e31482c418820c2),(2,p 0x172d4916a41120e61e314824418820c2),(3,p 0xb96a4911ce61a29481c318818c2),(1,p 0x16a50739c294a)] [])
theorem t53910_ok : checkTreeNode 12 85 10 [1,5,0,4,0,7,0,8,2,0,3] [9] [] t53910 = true := by
  decide +kernel
def t53909 : CertTree := (.branch false t89745 [(2,t89746),(4,t89747),(7,t89748)])
theorem t53909_ok : checkTreeNode 12 85 10 [1,5,0,4,0,7,8,0,2,9,3] [] [] t53909 = true := by
  dsimp only [t53909, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t89745_ok,t89746_ok,t89747_ok,t89748_ok]
  decide +kernel
def t53908 : CertTree := (.dual 9999 [(30,p 0xb96a48b5205a8e2d462e414844818840c2),(149,p 0xb96a48b5205a8e2d462e414834618830c2),(29,p 0xb96a48b5205a8e2d462a414834618830c2),(1151,p 0x2e5a922d481e314824418820c2),(139,p 0xb528314a1c318818c2),(139,p 0xb528314a)] [])
theorem t53908_ok : checkTreeNode 12 85 10 [1,5,0,4,0,7,8,9,2,0,3] [] [] t53908 = true := by
  decide +kernel
def t53907 : CertTree := (.branch false t89741 [(2,t89742),(7,t89743),(9,t89744)])
theorem t53907_ok : checkTreeNode 12 85 10 [1,5,0,4,9,7,8,0,2,0,3] [] [] t53907 = true := by
  dsimp only [t53907, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t89741_ok,t89742_ok,t89743_ok,t89744_ok]
  decide +kernel
def t53906 : CertTree := (.conflictDup 0 3 5 7)
theorem t53906_ok : checkTreeNode 12 85 10 [1,5,9,4,0,7,8,0,2,0,3] [] [] t53906 = true := by
  decide +kernel
def t53905 : CertTree := (.dual 48 [(2,p 0x172d492e5a0e250622394834518828c2),(1,p 0x172d492e4a0e21061e31482c418820c2),(2,p 0x172d492e420e21061e314824418820c2),(3,p 0xb96a49121071a29481c318818c2),(1,p 0x16a508420294a)] [])
theorem t53905_ok : checkTreeNode 12 85 10 [1,5,0,4,0,7,8,0,2,0,3] [9] [] t53905 = true := by
  decide +kernel
def t53904 : CertTree := (.conflictDup 3 5 9 11)
theorem t53904_ok : checkTreeNode 12 85 10 [1,5,0,4,8,7,0,0,2,9,3] [] [] t53904 = true := by
  decide +kernel
def t53903 : CertTree := (.branch false t89737 [(2,t89738),(6,t89739),(9,t89740)])
theorem t53903_ok : checkTreeNode 12 85 10 [1,5,0,4,8,7,0,9,2,0,3] [] [] t53903 = true := by
  dsimp only [t53903, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t89737_ok,t89738_ok,t89739_ok,t89740_ok]
  decide +kernel
def t53902 : CertTree := (.branch false t89733 [(2,t89734),(7,t89735),(9,t89736)])
theorem t53902_ok : checkTreeNode 12 85 10 [1,5,0,4,8,7,9,0,2,0,3] [] [] t53902 = true := by
  dsimp only [t53902, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t89733_ok,t89734_ok,t89735_ok,t89736_ok]
  decide +kernel
def t53901 : CertTree := (.conflictDup 0 3 4 6)
theorem t53901_ok : checkTreeNode 12 85 10 [1,5,9,4,8,7,0,0,2,0,3] [] [] t53901 = true := by
  decide +kernel
def t53900 : CertTree := (.dual 48 [(2,p 0x172d492eb92730839439c834518828c2),(1,p 0xb96a4974c839839ca2c418820c2),(2,p 0xb96a49744839839ca24418820c2),(3,p 0x5cb5248a239cc1c318818c2),(1,p 0x2d4a2239ce)] [])
theorem t53900_ok : checkTreeNode 12 85 10 [1,5,0,4,8,7,0,0,2,0,3] [9] [] t53900 = true := by
  decide +kernel
def t53899 : CertTree := (.conflictDup 3 5 8 10)
theorem t53899_ok : checkTreeNode 12 85 10 [1,5,0,4,7,0,0,8,2,9,3] [] [] t53899 = true := by
  decide +kernel
def t53898 : CertTree := (.dual 9999 [(833,p 0xb96a48b5205a8e4c931439882c518828c2),(278,p 0xb96a48b5205a8e44731431882c518828c2),(370,p 0x2e5292)] [])
theorem t53898_ok : checkTreeNode 12 85 10 [1,5,0,4,7,0,9,8,2,0,3] [] [] t53898 = true := by
  decide +kernel
def t53897 : CertTree := (.advance 7 9 t89732)
theorem t53897_ok : checkTreeNode 12 85 10 [1,5,0,4,7,9,0,8,2,0,3] [] [] t53897 = true := by
  dsimp only [t53897, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t89732_ok]
  decide +kernel
def t53896 : CertTree := (.dual 48 [(2,p 0x2e5a922d482e99062873103186),(1,p 0x172d4916a4134473143188),(2,p 0x172d4916a4114473143188),(3,p 0x5cb52489e318a),(1,p 0x2d4a1e318c)] [])
theorem t53896_ok : checkTreeNode 12 85 10 [1,5,9,4,7,0,0,8,2,0,3] [] [] t53896 = true := by
  decide +kernel
def t53895 : CertTree := (.dual 48 [(2,p 0x172d4916a4174c8314398834518828c2),(1,p 0x172d4916a41344731431882c418820c2),(2,p 0x172d4916a411447314318824418820c2),(3,p 0x5cb52489e318a1c318818c2),(1,p 0x2d4a1e318c)] [])
theorem t53895_ok : checkTreeNode 12 85 10 [1,5,0,4,7,0,0,8,2,0,3] [9] [] t53895 = true := by
  decide +kernel
def t53894 : CertTree := (.conflictDup 3 5 8 10)
theorem t53894_ok : checkTreeNode 12 85 10 [1,5,0,4,7,0,8,0,2,9,3] [] [] t53894 = true := by
  decide +kernel
def t53893 : CertTree := (.conflictDup 3 5 7 9)
theorem t53893_ok : checkTreeNode 12 85 10 [1,5,0,4,7,0,8,9,2,0,3] [] [] t53893 = true := by
  decide +kernel
def t53892 : CertTree := (.branch false t89728 [(2,t89729),(7,t89730),(9,t89731)])
theorem t53892_ok : checkTreeNode 12 85 10 [1,5,0,4,7,9,8,0,2,0,3] [] [] t53892 = true := by
  dsimp only [t53892, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t89728_ok,t89729_ok,t89730_ok,t89731_ok]
  decide +kernel
def t53891 : CertTree := (.dual 48 [(2,p 0x2e5a925cb41c99062873103186),(1,p 0x172d492e4a0e4473143188),(2,p 0x172d492e420e4473143188),(3,p 0xb96a49121071e318a),(1,p 0x16a508420318c)] [])
theorem t53891_ok : checkTreeNode 12 85 10 [1,5,9,4,7,0,8,0,2,0,3] [] [] t53891 = true := by
  decide +kernel
def t53890 : CertTree := (.dual 48 [(2,p 0x172d492e5a0e4c8314398834518828c2),(1,p 0x172d492e4a0e44731431882c418820c2),(2,p 0x172d492e420e447314318824418820c2),(3,p 0xb96a49121071e318a1c318818c2),(1,p 0x16a508420318c)] [])
theorem t53890_ok : checkTreeNode 12 85 10 [1,5,0,4,7,0,8,0,2,0,3] [9] [] t53890 = true := by
  decide +kernel
def t53889 : CertTree := (.conflictDup 3 5 8 10)
theorem t53889_ok : checkTreeNode 12 85 10 [1,5,0,4,7,8,0,0,2,9,3] [] [] t53889 = true := by
  decide +kernel
def t53888 : CertTree := (.conflictDup 3 5 7 9)
theorem t53888_ok : checkTreeNode 12 85 10 [1,5,0,4,7,8,0,9,2,0,3] [] [] t53888 = true := by
  decide +kernel
def t53887 : CertTree := (.branch false t89724 [(2,t89725),(7,t89726),(9,t89727)])
theorem t53887_ok : checkTreeNode 12 85 10 [1,5,0,4,7,8,9,0,2,0,3] [] [] t53887 = true := by
  dsimp only [t53887, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t89724_ok,t89725_ok,t89726_ok,t89727_ok]
  decide +kernel
def t53886 : CertTree := (.conflictDup 0 3 4 6)
theorem t53886_ok : checkTreeNode 12 85 10 [1,5,9,4,7,8,0,0,2,0,3] [] [] t53886 = true := by
  decide +kernel
def t53885 : CertTree := (.dual 48 [(2,p 0x172d492eb92730839439c834518828c2),(1,p 0xb96a4974c839839ca2c418820c2),(2,p 0xb96a49744839839ca24418820c2),(3,p 0x5cb5248a239cc1c318818c2),(1,p 0x2d4a2239ce)] [])
theorem t53885_ok : checkTreeNode 12 85 10 [1,5,0,4,7,8,0,0,2,0,3] [9] [] t53885 = true := by
  decide +kernel
def t28729 : CertTree := (.branch false t53946 [(2,t53947),(4,t53948),(7,t53949),(9,t53950)])
theorem t28729_ok : checkTreeNode 12 85 9 [1,7,0,4,0,5,6,0,2,0,3] [] [] t28729 = true := by
  dsimp only [t28729, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t53946_ok,t53947_ok,t53948_ok,t53949_ok,t53950_ok]
  decide +kernel
def t28728 : CertTree := (.branch false t53941 [(2,t53942),(4,t53943),(6,t53944),(7,t53945)])
theorem t28728_ok : checkTreeNode 12 85 9 [1,6,0,4,0,5,0,0,2,8,3] [] [] t28728 = true := by
  dsimp only [t28728, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t53941_ok,t53942_ok,t53943_ok,t53944_ok,t53945_ok]
  decide +kernel
def t28727 : CertTree := (.dual 10003 [(1071,p 0x172d4916a41324e61e31482c418820c2),(358,p 0x172d4916a41320e61e31482c418820c2),(357,p 0x2e5a921ce71a2948)] [])
theorem t28727_ok : checkTreeNode 12 85 9 [1,6,0,4,0,5,0,8,2,0,3] [] [] t28727 = true := by
  decide +kernel
def t28726 : CertTree := (.branch false t53936 [(2,t53937),(4,t53938),(7,t53939),(9,t53940)])
theorem t28726_ok : checkTreeNode 12 85 9 [1,6,0,4,0,5,8,0,2,0,3] [] [] t28726 = true := by
  dsimp only [t28726, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t53936_ok,t53937_ok,t53938_ok,t53939_ok,t53940_ok]
  decide +kernel
def t28725 : CertTree := (.dual 9997 [(123,p 0x172d492eb94730939449c834618830c2),(741,p 0x172d492e992730739439c834518828c2),(1111,p 0xb96a4933c739818c6)] [])
theorem t28725_ok : checkTreeNode 12 85 9 [1,6,0,4,8,5,0,0,2,0,3] [] [] t28725 = true := by
  decide +kernel
def t28724 : CertTree := (.dual 9999 [(417,p 0x172d492e992730f18a40c51852882942),(416,p 0x5cb524ba641cc3c62902946),(1250,p 0x2e5a924d11ce61a2948)] [])
theorem t28724_ok : checkTreeNode 12 85 9 [1,6,8,4,0,5,0,0,2,0,3] [] [] t28724 = true := by
  decide +kernel
def t28723 : CertTree := (.dual 48 [(2,p 0x2e5a925d724e622394834518828c2),(1,p 0x2e5a925d320e61e31482c418820c2),(2,p 0x2e5a925d120e61e314824418820c2),(3,p 0x2e5a924511ce61a29481c318818c2),(1,p 0x5a9444739c294a)] [])
theorem t28723_ok : checkTreeNode 12 85 9 [1,6,0,4,0,5,0,0,2,0,3] [8] [] t28723 = true := by
  decide +kernel
def t28722 : CertTree := (.dual 9 [(1,p 0x5d33c731439882c518828c2),(3,p 0x89e318c)] [])
theorem t28722_ok : checkTreeNode 12 85 9 [1,6,0,4,5,0,0,0,2,8,3] [] [] t28722 = true := by
  decide +kernel
def t28721 : CertTree := (.dual 9999 [(451,p 0x172d4916a4174c9314398834518828c2),(75,p 0x172d4916a4154c8314398834518828c2),(677,p 0x172d4916a4133c731431882c418820c2),(451,p 0x5cb52479a318a)] [])
theorem t28721_ok : checkTreeNode 12 85 9 [1,6,0,4,5,0,0,8,2,0,3] [] [] t28721 = true := by
  decide +kernel
def t28720 : CertTree := (.advance 3 5 t53935)
theorem t28720_ok : checkTreeNode 12 85 9 [1,6,0,4,5,0,8,0,2,0,3] [] [] t28720 = true := by
  dsimp only [t28720, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t53935_ok]
  decide +kernel
def t28719 : CertTree := (.dual 10003 [(667,p 0x172d492ea92730939439c834618830c2),(222,p 0x5cb52499e39cc24318818c2),(1111,p 0xb96a4933c739818c6)] [])
theorem t28719_ok : checkTreeNode 12 85 9 [1,6,0,4,5,8,0,0,2,0,3] [] [] t28719 = true := by
  decide +kernel
def t28718 : CertTree := (.dual 48 [(2,p 0x5cb524bae99062873103186),(1,p 0x2e5a925d34473143188),(2,p 0x2e5a925d14473143188),(3,p 0x172d492289e318a),(1,p 0xb52889e318c)] [])
theorem t28718_ok : checkTreeNode 12 85 9 [1,6,8,4,5,0,0,0,2,0,3] [] [] t28718 = true := by
  decide +kernel
def t28717 : CertTree := (.dual 48 [(2,p 0x2e5a925d74c8314398834518828c2),(1,p 0x2e5a925d344731431882c418820c2),(2,p 0x2e5a925d1447314318824418820c2),(3,p 0x172d492289e318a1c318818c2),(1,p 0xb52889e318c)] [])
theorem t28717_ok : checkTreeNode 12 85 9 [1,6,0,4,5,0,0,0,2,0,3] [8] [] t28717 = true := by
  decide +kernel
def t28716 : CertTree := (.branch false t53930 [(2,t53931),(4,t53932),(5,t53933),(7,t53934)])
theorem t28716_ok : checkTreeNode 12 85 9 [1,5,0,4,0,0,7,0,2,8,3] [] [] t28716 = true := by
  dsimp only [t28716, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t53930_ok,t53931_ok,t53932_ok,t53933_ok,t53934_ok]
  decide +kernel
def t28715 : CertTree := (.dual 10002 [(417,p 0x172d4916a40b51c9a2394834518828c2),(500,p 0x172d4916a40b51c9a239482c418820c2),(333,p 0x172d4916a40b51c89a29482c418820c2)] [])
theorem t28715_ok : checkTreeNode 12 85 9 [1,5,0,4,0,0,7,8,2,0,3] [] [] t28715 = true := by
  decide +kernel
def t28714 : CertTree := (.branch false t53925 [(2,t53926),(4,t53927),(7,t53928),(9,t53929)])
theorem t28714_ok : checkTreeNode 12 85 9 [1,5,0,4,0,8,7,0,2,0,3] [] [] t28714 = true := by
  dsimp only [t28714, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t53925_ok,t53926_ok,t53927_ok,t53928_ok,t53929_ok]
  decide +kernel
def t28713 : CertTree := (.branch false t53920 [(2,t53921),(5,t53922),(7,t53923),(9,t53924)])
theorem t28713_ok : checkTreeNode 12 85 9 [1,5,0,4,8,0,7,0,2,0,3] [] [] t28713 = true := by
  dsimp only [t28713, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t53920_ok,t53921_ok,t53922_ok,t53923_ok,t53924_ok]
  decide +kernel
def t28712 : CertTree := (.dual 4 [(1,p 0x2e5a924c941c79e2948)] [])
theorem t28712_ok : checkTreeNode 12 85 9 [1,5,8,4,0,0,7,0,2,0,3] [] [] t28712 = true := by
  decide +kernel
def t28711 : CertTree := (.dual 48 [(2,p 0x2e5a925cb41c9a2394834518828c2),(1,p 0x2e5a925c941c89e31482c418820c2),(2,p 0x2e5a925c841c89e314824418820c2),(3,p 0x2e5a9244841c79a29481c318818c2),(1,p 0x5a9421081a294a)] [])
theorem t28711_ok : checkTreeNode 12 85 9 [1,5,0,4,0,0,7,0,2,0,3] [8] [] t28711 = true := by
  decide +kernel
def t28710 : CertTree := (.branch false t53915 [(2,t53916),(4,t53917),(6,t53918),(7,t53919)])
theorem t28710_ok : checkTreeNode 12 85 9 [1,5,0,4,0,7,0,0,2,8,3] [] [] t28710 = true := by
  dsimp only [t28710, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t53915_ok,t53916_ok,t53917_ok,t53918_ok,t53919_ok]
  decide +kernel
def t28709 : CertTree := (.branch false t53910 [(2,t53911),(4,t53912),(6,t53913),(9,t53914)])
theorem t28709_ok : checkTreeNode 12 85 9 [1,5,0,4,0,7,0,8,2,0,3] [] [] t28709 = true := by
  dsimp only [t28709, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t53910_ok,t53911_ok,t53912_ok,t53913_ok,t53914_ok]
  decide +kernel
def t28708 : CertTree := (.branch false t53905 [(2,t53906),(4,t53907),(7,t53908),(9,t53909)])
theorem t28708_ok : checkTreeNode 12 85 9 [1,5,0,4,0,7,8,0,2,0,3] [] [] t28708 = true := by
  dsimp only [t28708, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t53905_ok,t53906_ok,t53907_ok,t53908_ok,t53909_ok]
  decide +kernel
def t28707 : CertTree := (.branch false t53900 [(2,t53901),(6,t53902),(7,t53903),(9,t53904)])
theorem t28707_ok : checkTreeNode 12 85 9 [1,5,0,4,8,7,0,0,2,0,3] [] [] t28707 = true := by
  dsimp only [t28707, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t53900_ok,t53901_ok,t53902_ok,t53903_ok,t53904_ok]
  decide +kernel
def t28706 : CertTree := (.dual 9999 [(417,p 0x172d492e992730f18a40c51852882942),(416,p 0x5cb524ba641cc3c62902946),(1250,p 0x2e5a924d11ce61a2948)] [])
theorem t28706_ok : checkTreeNode 12 85 9 [1,5,8,4,0,7,0,0,2,0,3] [] [] t28706 = true := by
  decide +kernel
def t28705 : CertTree := (.dual 48 [(2,p 0x2e5a925d724e622394834518828c2),(1,p 0x2e5a925d320e61e31482c418820c2),(2,p 0x2e5a925d120e61e314824418820c2),(3,p 0x2e5a924511ce61a29481c318818c2),(1,p 0x5a9444739c294a)] [])
theorem t28705_ok : checkTreeNode 12 85 9 [1,5,0,4,0,7,0,0,2,0,3] [8] [] t28705 = true := by
  decide +kernel
def t28704 : CertTree := (.conflictDup 3 5 9 11)
theorem t28704_ok : checkTreeNode 12 85 9 [1,5,0,4,7,0,0,0,2,8,3] [] [] t28704 = true := by
  decide +kernel
def t28703 : CertTree := (.branch false t53895 [(2,t53896),(5,t53897),(6,t53898),(9,t53899)])
theorem t28703_ok : checkTreeNode 12 85 9 [1,5,0,4,7,0,0,8,2,0,3] [] [] t28703 = true := by
  dsimp only [t28703, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t53895_ok,t53896_ok,t53897_ok,t53898_ok,t53899_ok]
  decide +kernel
def t28702 : CertTree := (.branch false t53890 [(2,t53891),(5,t53892),(7,t53893),(9,t53894)])
theorem t28702_ok : checkTreeNode 12 85 9 [1,5,0,4,7,0,8,0,2,0,3] [] [] t28702 = true := by
  dsimp only [t28702, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t53890_ok,t53891_ok,t53892_ok,t53893_ok,t53894_ok]
  decide +kernel
def t28701 : CertTree := (.branch false t53885 [(2,t53886),(6,t53887),(7,t53888),(9,t53889)])
theorem t28701_ok : checkTreeNode 12 85 9 [1,5,0,4,7,8,0,0,2,0,3] [] [] t28701 = true := by
  dsimp only [t28701, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t53885_ok,t53886_ok,t53887_ok,t53888_ok,t53889_ok]
  decide +kernel
def t28700 : CertTree := (.dual 48 [(2,p 0x5cb524bae99062873103186),(1,p 0x2e5a925d34473143188),(2,p 0x2e5a925d14473143188),(3,p 0x172d492289e318a),(1,p 0xb52889e318c)] [])
theorem t28700_ok : checkTreeNode 12 85 9 [1,5,8,4,7,0,0,0,2,0,3] [] [] t28700 = true := by
  decide +kernel
def t28699 : CertTree := (.dual 48 [(2,p 0x2e5a925d74c8314398834518828c2),(1,p 0x2e5a925d344731431882c418820c2),(2,p 0x2e5a925d1447314318824418820c2),(3,p 0x172d492289e318a1c318818c2),(1,p 0xb52889e318c)] [])
theorem t28699_ok : checkTreeNode 12 85 9 [1,5,0,4,7,0,0,0,2,0,3] [8] [] t28699 = true := by
  decide +kernel
def t14486 : CertTree := (.conflictDup 7 9 9 11)
theorem t14486_ok : checkTreeNode 12 85 8 [1,0,0,4,0,5,0,7,2,6,3] [] [] t14486 = true := by
  decide +kernel
def t14485 : CertTree := (.dual 40 [(1,p 0x5cb41c5a0c4472907962882),(3,p 0x5ca41c4a0c3c72905922082),(4,p 0x529448a1082),(3,p 0x14a50a1082)] [])
theorem t14485_ok : checkTreeNode 12 85 8 [1,0,0,4,0,5,7,0,2,6,3] [] [] t14485 = true := by
  decide +kernel
def t14484 : CertTree := (.conflictDup 3 5 8 11)
theorem t14484_ok : checkTreeNode 12 85 8 [1,0,0,4,7,5,0,0,2,6,3] [] [] t14484 = true := by
  decide +kernel
def t14483 : CertTree := (.conflictDup 2 4 8 11)
theorem t14483_ok : checkTreeNode 12 85 8 [1,0,7,4,0,5,0,0,2,6,3] [] [] t14483 = true := by
  decide +kernel
def t14482 : CertTree := (.conflictDup 0 2 8 10)
theorem t14482_ok : checkTreeNode 12 85 8 [1,7,0,4,0,5,0,0,2,6,3] [] [] t14482 = true := by
  decide +kernel
def t14481 : CertTree := (.dual 48 [(2,p 0xbae49cc4472906962882),(1,p 0xba641cc3c62905922082),(2,p 0xba241cc3c62904922082),(3,p 0x8a239cc34529038e1882),(1,p 0x2239ce14a50a1082)] [])
theorem t14481_ok : checkTreeNode 12 85 8 [1,0,0,4,0,5,0,0,2,6,3] [7] [] t14481 = true := by
  decide +kernel
def t14480 : CertTree := (.dual 40 [(1,p 0x5cb41c5a0c4472907962882),(3,p 0x5ca41c4a0c3c72905922082),(4,p 0x529448a1082),(3,p 0x14a50a1082)] [])
theorem t14480_ok : checkTreeNode 12 85 8 [1,0,0,4,0,5,6,0,2,7,3] [] [] t14480 = true := by
  decide +kernel
def t14479 : CertTree := (.dual 48 [(2,p 0xb96a48b5205a8e4472906962882),(1,p 0x5cb5245a903c62905922082),(2,p 0x5cb5245a903c62904922082),(3,p 0x2e5a9234529038e1882),(1,p 0x5a9414a50a1082)] [])
theorem t14479_ok : checkTreeNode 12 85 8 [1,0,0,4,0,5,6,7,2,0,3] [] [] t14479 = true := by
  decide +kernel
def t14478 : CertTree := (.conflictDup 3 5 5 7)
theorem t14478_ok : checkTreeNode 12 85 8 [1,0,0,4,7,5,6,0,2,0,3] [] [] t14478 = true := by
  decide +kernel
def t14477 : CertTree := (.conflictDup 2 4 5 7)
theorem t14477_ok : checkTreeNode 12 85 8 [1,0,7,4,0,5,6,0,2,0,3] [] [] t14477 = true := by
  decide +kernel
def t14476 : CertTree := (.advance 0 2 t28729)
theorem t14476_ok : checkTreeNode 12 85 8 [1,7,0,4,0,5,6,0,2,0,3] [] [] t14476 = true := by
  dsimp only [t14476, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t28729_ok]
  decide +kernel
def t14475 : CertTree := (.dual 48 [(2,p 0x2e5a925cb41c4a0c4472906962882),(1,p 0x2e5a925c941c420c3c62905922082),(2,p 0x2e5a925c841c420c3c62904922082),(3,p 0x172d4922420e34529038e1882),(1,p 0xb528421014a50a1082)] [])
theorem t14475_ok : checkTreeNode 12 85 8 [1,0,0,4,0,5,6,0,2,0,3] [7] [] t14475 = true := by
  decide +kernel
def t14474 : CertTree := (.branch false t28723 [(2,t28724),(4,t28725),(6,t28726),(7,t28727),(9,t28728)])
theorem t14474_ok : checkTreeNode 12 85 8 [1,6,0,4,0,5,0,0,2,0,3] [] [] t14474 = true := by
  dsimp only [t14474, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t28723_ok,t28724_ok,t28725_ok,t28726_ok,t28727_ok,t28728_ok]
  decide +kernel
def t14473 : CertTree := (.branch false t28717 [(2,t28718),(5,t28719),(6,t28720),(7,t28721),(9,t28722)])
theorem t14473_ok : checkTreeNode 12 85 8 [1,6,0,4,5,0,0,0,2,0,3] [] [] t14473 = true := by
  dsimp only [t14473, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t28717_ok,t28718_ok,t28719_ok,t28720_ok,t28721_ok,t28722_ok]
  decide +kernel
def t14472 : CertTree := (.dual 10002 [(1667,p 0xba679a314824418820c2),(3333,p 0x79a294a)] [])
theorem t14472_ok : checkTreeNode 12 85 8 [1,5,0,4,0,0,0,0,2,7,3] [] [] t14472 = true := by
  decide +kernel
def t14471 : CertTree := (.dual 10002 [(1111,p 0x2e5a922d482699e31482c418820c2),(556,p 0x2e5a922d482679a314824318818c2)] [])
theorem t14471_ok : checkTreeNode 12 85 8 [1,5,0,4,0,0,0,7,2,0,3] [] [] t14471 = true := by
  decide +kernel
def t14470 : CertTree := (.branch false t28711 [(2,t28712),(4,t28713),(5,t28714),(7,t28715),(9,t28716)])
theorem t14470_ok : checkTreeNode 12 85 8 [1,5,0,4,0,0,7,0,2,0,3] [] [] t14470 = true := by
  dsimp only [t14470, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t28711_ok,t28712_ok,t28713_ok,t28714_ok,t28715_ok,t28716_ok]
  decide +kernel
def t14469 : CertTree := (.branch false t28705 [(2,t28706),(4,t28707),(6,t28708),(7,t28709),(9,t28710)])
theorem t14469_ok : checkTreeNode 12 85 8 [1,5,0,4,0,7,0,0,2,0,3] [] [] t14469 = true := by
  dsimp only [t14469, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t28705_ok,t28706_ok,t28707_ok,t28708_ok,t28709_ok,t28710_ok]
  decide +kernel
def t14468 : CertTree := (.branch false t28699 [(2,t28700),(5,t28701),(6,t28702),(7,t28703),(9,t28704)])
theorem t14468_ok : checkTreeNode 12 85 8 [1,5,0,4,7,0,0,0,2,0,3] [] [] t14468 = true := by
  dsimp only [t14468, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t28699_ok,t28700_ok,t28701_ok,t28702_ok,t28703_ok,t28704_ok]
  decide +kernel
def t14467 : CertTree := (.dual 10001 [(263,p 0x2e5a925d74d11ca40c51852882942),(790,p 0xb96a4974d13c62902946),(789,p 0x5cb5248a279a2948)] [])
theorem t14467_ok : checkTreeNode 12 85 8 [1,5,7,4,0,0,0,0,2,0,3] [] [] t14467 = true := by
  decide +kernel
def t14466 : CertTree := (.dual 48 [(2,p 0x5cb524bae9a2394834518828c2),(1,p 0x5cb524ba689e31482c418820c2),(2,p 0x5cb524ba289e314824418820c2),(3,p 0x5cb5248a279a29481c318818c2),(1,p 0x2d4a2279a294a)] [])
theorem t14466_ok : checkTreeNode 12 85 8 [1,5,0,4,0,0,0,0,2,0,3] [7] [] t14466 = true := by
  decide +kernel
def t6735 : CertTree := (.branch false t14481 [(1,t14482),(2,t14483),(4,t14484),(6,t14485),(7,t14486)])
theorem t6735_ok : checkTreeNode 12 85 7 [1,0,0,4,0,5,0,0,2,6,3] [] [] t6735 = true := by
  dsimp only [t6735, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t14481_ok,t14482_ok,t14483_ok,t14484_ok,t14485_ok,t14486_ok]
  decide +kernel
def t6734 : CertTree := (.dual 10003 [(357,p 0x2e5a922d482e49cc4462905922082),(1072,p 0x2e5a922d482641cc3c62905922082),(357,p 0x529418a50a1082),(357,p 0x529414a50a1082)] [])
theorem t6734_ok : checkTreeNode 12 85 7 [1,0,0,4,0,5,0,6,2,0,3] [] [] t6734 = true := by
  decide +kernel
def t6733 : CertTree := (.branch false t14475 [(1,t14476),(2,t14477),(4,t14478),(7,t14479),(9,t14480)])
theorem t6733_ok : checkTreeNode 12 85 7 [1,0,0,4,0,5,6,0,2,0,3] [] [] t6733 = true := by
  dsimp only [t6733, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t14475_ok,t14476_ok,t14477_ok,t14478_ok,t14479_ok,t14480_ok]
  decide +kernel
def t6732 : CertTree := (.dual 10002 [(386,p 0x2e5a925d72ce612728939069a3082),(296,p 0x2e5a925d324e60e728739069a3082),(363,p 0xb96a4933c739848a1082),(364,p 0xb96a4913c739848a1082),(364,p 0xb96a48842038a1082)] [])
theorem t6732_ok : checkTreeNode 12 85 7 [1,0,0,4,6,5,0,0,2,0,3] [] [] t6732 = true := by
  decide +kernel
def t6731 : CertTree := (.dual 16 [(1,p 0x2e5a925d324e61e394818a3122082),(1,p 0x2e5a925d320e61e314814a3122082),(1,p 0x5cb52489e39cc18a50e1882)] [])
theorem t6731_ok : checkTreeNode 12 85 7 [1,0,6,4,0,5,0,0,2,0,3] [] [] t6731 = true := by
  decide +kernel
def t6730 : CertTree := (.advance 0 2 t14474)
theorem t6730_ok : checkTreeNode 12 85 7 [1,6,0,4,0,5,0,0,2,0,3] [] [] t6730 = true := by
  dsimp only [t6730, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t14474_ok]
  decide +kernel
def t6729 : CertTree := (.dual 48 [(2,p 0x5cb524bae49cc4472906962882),(1,p 0x5cb524ba641cc3c62905922082),(2,p 0x5cb524ba241cc3c62904922082),(3,p 0x5cb5248a239cc34529038e1882),(1,p 0x2d4a2239ce14a50a1082)] [])
theorem t6729_ok : checkTreeNode 12 85 7 [1,0,0,4,0,5,0,0,2,0,3] [6] [] t6729 = true := by
  decide +kernel
def t6728 : CertTree := (.conflictDup 3 5 9 11)
theorem t6728_ok : checkTreeNode 12 85 7 [1,0,0,4,5,0,0,0,2,6,3] [] [] t6728 = true := by
  decide +kernel
def t6727 : CertTree := (.dual 10003 [(357,p 0x2e5a922d482e99062863105922082),(1072,p 0x2e5a922d482688e62863105922082),(357,p 0x14a50d18c50a1082),(357,p 0x294a0a1082)] [])
theorem t6727_ok : checkTreeNode 12 85 7 [1,0,0,4,5,0,0,6,2,0,3] [] [] t6727 = true := by
  decide +kernel
def t6726 : CertTree := (.dual 10003 [(769,p 0x2e5a925cb41c99062873106962882),(257,p 0x2e5a925c941c78e62873105962882),(769,p 0x2e529218c60a1082)] [])
theorem t6726_ok : checkTreeNode 12 85 7 [1,0,0,4,5,0,6,0,2,0,3] [] [] t6726 = true := by
  decide +kernel
def t6725 : CertTree := (.dual 10002 [(386,p 0x2e5a925d72ce612728939069a3082),(296,p 0x2e5a925d324e60e728739069a3082),(363,p 0xb96a4933c739848a1082),(364,p 0xb96a4913c739848a1082),(364,p 0xb96a48842038a1082)] [])
theorem t6725_ok : checkTreeNode 12 85 7 [1,0,0,4,5,6,0,0,2,0,3] [] [] t6725 = true := by
  decide +kernel
def t6724 : CertTree := (.dual 48 [(2,p 0x2e5a925d74c8314398818c3162882),(1,p 0x172d492e9a2398a18c4122082),(2,p 0x172d492e8a2398a18c4122082),(3,p 0xb96a49144f18c50e1882),(1,p 0x5a9444f18c60a1082)] [])
theorem t6724_ok : checkTreeNode 12 85 7 [1,0,6,4,5,0,0,0,2,0,3] [] [] t6724 = true := by
  decide +kernel
def t6723 : CertTree := (.advance 0 2 t14473)
theorem t6723_ok : checkTreeNode 12 85 7 [1,6,0,4,5,0,0,0,2,0,3] [] [] t6723 = true := by
  dsimp only [t6723, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t14473_ok]
  decide +kernel
def t6722 : CertTree := (.dual 48 [(2,p 0x5cb524bae99062873106962882),(1,p 0x5cb524ba688e62863105922082),(2,p 0x5cb524ba288e62863104922082),(3,p 0x2e5a924513c631438e1882),(1,p 0x5a9444f18c60a1082)] [])
theorem t6722_ok : checkTreeNode 12 85 7 [1,0,0,4,5,0,0,0,2,0,3] [6] [] t6722 = true := by
  decide +kernel
def t6721 : CertTree := (.branch false t14466 [(2,t14467),(4,t14468),(5,t14469),(6,t14470),(7,t14471),(9,t14472)])
theorem t6721_ok : checkTreeNode 12 85 7 [1,5,0,4,0,0,0,0,2,0,3] [] [] t6721 = true := by
  dsimp only [t6721, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t14466_ok,t14467_ok,t14468_ok,t14469_ok,t14470_ok,t14471_ok,t14472_ok]
  decide +kernel
def t2535 : CertTree := (.branch false t6729 [(1,t6730),(2,t6731),(4,t6732),(6,t6733),(7,t6734),(9,t6735)])
theorem t2535_ok : checkTreeNode 12 85 6 [1,0,0,4,0,5,0,0,2,0,3] [] [] t2535 = true := by
  dsimp only [t2535, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t6729_ok,t6730_ok,t6731_ok,t6732_ok,t6733_ok,t6734_ok,t6735_ok]
  decide +kernel
def t2534 : CertTree := (.branch false t6722 [(1,t6723),(2,t6724),(5,t6725),(6,t6726),(7,t6727),(9,t6728)])
theorem t2534_ok : checkTreeNode 12 85 6 [1,0,0,4,5,0,0,0,2,0,3] [] [] t2534 = true := by
  dsimp only [t2534, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t6722_ok,t6723_ok,t6724_ok,t6725_ok,t6726_ok,t6727_ok,t6728_ok]
  decide +kernel
def t2533 : CertTree := (.dual 10002 [(140,p 0x5cb524baa99e39481ca3162882),(1224,p 0x5cb524ba689e314814a3122082),(174,p 0x5cb52489e79a314814a3122082),(245,p 0x2e5a923cf14a50a1082)] [])
theorem t2533_ok : checkTreeNode 12 85 6 [1,0,5,4,0,0,0,0,2,0,3] [] [] t2533 = true := by
  decide +kernel
def t2532 : CertTree := (.advance 0 2 t6721)
theorem t2532_ok : checkTreeNode 12 85 6 [1,5,0,4,0,0,0,0,2,0,3] [] [] t2532 = true := by
  dsimp only [t2532, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t6721_ok]
  decide +kernel
def t2531 : CertTree := (.dual 48 [(2,p 0xb96a4975d34472906962882),(1,p 0xb96a4974d13c62905922082),(2,p 0xb96a4974513c62904922082),(3,p 0xb96a49144f34529038e1882),(1,p 0x16a5113cd14a50a1082)] [])
theorem t2531_ok : checkTreeNode 12 85 6 [1,0,0,4,0,0,0,0,2,0,3] [5] [] t2531 = true := by
  decide +kernel
end Pure12L85
