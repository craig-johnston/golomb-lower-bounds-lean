import Pure11L72C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000

namespace Pure11L72
open LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge
open LeapsInBounds.Golomb
def t215776 : CertTree := (.conflictDup 4 6 6 9)
theorem t215776_ok : checkTreeNode 11 72 14 [5,1,0,2,9,13,10,8,4,3] [] [] t215776 = true := by
  decide +kernel
def t215775 : CertTree := (.conflictDup 2 4 7 10)
theorem t215775_ok : checkTreeNode 11 72 14 [5,1,13,2,9,0,10,8,4,3] [] [] t215775 = true := by
  decide +kernel
def t215774 : CertTree := (.dual 9 [(1,p 0x44831439882c518828c2)] [])
theorem t215774_ok : checkTreeNode 11 72 14 [5,1,0,2,9,0,10,8,4,3] [13] [] t215774 = true := by
  decide +kernel
def t215773 : CertTree := (.conflictDup 3 6 6 8)
theorem t215773_ok : checkTreeNode 11 72 14 [5,1,0,2,9,10,13,8,4,3] [] [] t215773 = true := by
  decide +kernel
def t215772 : CertTree := (.conflictDup 2 4 7 10)
theorem t215772_ok : checkTreeNode 11 72 14 [5,1,13,2,9,10,0,8,4,3] [] [] t215772 = true := by
  decide +kernel
def t215771 : CertTree := (.dual 4 [(1,p 0xf1ce61220c4)] [])
theorem t215771_ok : checkTreeNode 11 72 14 [5,1,0,2,9,10,0,8,4,3] [13] [] t215771 = true := by
  decide +kernel
def t215770 : CertTree := (.conflictDup 1 3 7 9)
theorem t215770_ok : checkTreeNode 11 72 14 [5,1,13,2,9,12,8,10,4,3] [] [] t215770 = true := by
  decide +kernel
def t215769 : CertTree := (.dual 9 [(1,p 0x2c518828c2)] [])
theorem t215769_ok : checkTreeNode 11 72 14 [5,1,0,2,9,12,8,10,4,3] [13] [] t215769 = true := by
  decide +kernel
def t215768 : CertTree := (.conflictDup 2 4 7 9)
theorem t215768_ok : checkTreeNode 11 72 14 [5,1,13,2,8,9,12,11,4,3] [] [] t215768 = true := by
  decide +kernel
def t215767 : CertTree := (.dual 30 [(1,p 0x34518828c2),(2,p 0x2c418820c2),(2,p 0x1c318818c2)] [])
theorem t215767_ok : checkTreeNode 11 72 14 [5,1,0,2,8,9,12,11,4,3] [13] [] t215767 = true := by
  decide +kernel
def t199098 : CertTree := (.branch false t215774 [(2,t215775),(5,t215776)])
theorem t199098_ok : checkTreeNode 11 72 13 [5,1,0,2,9,0,10,8,4,3] [] [] t199098 = true := by
  dsimp only [t199098, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t215774_ok,t215775_ok,t215776_ok]
  decide +kernel
def t199097 : CertTree := (.branch false t215771 [(2,t215772),(6,t215773)])
theorem t199097_ok : checkTreeNode 11 72 13 [5,1,0,2,9,10,0,8,4,3] [] [] t199097 = true := by
  dsimp only [t199097, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t215771_ok,t215772_ok,t215773_ok]
  decide +kernel
def t199096 : CertTree := (.branch false t215769 [(2,t215770)])
theorem t199096_ok : checkTreeNode 11 72 13 [5,1,0,2,9,12,8,10,4,3] [] [] t199096 = true := by
  dsimp only [t199096, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t215769_ok,t215770_ok]
  decide +kernel
def t199095 : CertTree := (.conflictDup 2 4 7 9)
theorem t199095_ok : checkTreeNode 11 72 13 [5,1,12,2,9,0,8,10,4,3] [] [] t199095 = true := by
  decide +kernel
def t199094 : CertTree := (.dual 7 [(1,p 0x44731439882c418820c2)] [])
theorem t199094_ok : checkTreeNode 11 72 13 [5,1,0,2,9,0,8,10,4,3] [12] [] t199094 = true := by
  decide +kernel
def t199093 : CertTree := (.conflictDup 4 6 7 10)
theorem t199093_ok : checkTreeNode 11 72 13 [5,1,0,2,9,10,8,12,4,3] [] [] t199093 = true := by
  decide +kernel
def t199092 : CertTree := (.conflictDup 0 3 5 7)
theorem t199092_ok : checkTreeNode 11 72 13 [5,1,12,2,9,10,8,0,4,3] [] [] t199092 = true := by
  decide +kernel
def t199091 : CertTree := (.dual 10 [(1,p 0x54a41c420c34518828c2)] [])
theorem t199091_ok : checkTreeNode 11 72 13 [5,1,0,2,9,10,8,0,4,3] [12] [] t199091 = true := by
  decide +kernel
def t199090 : CertTree := (.conflictDup 3 6 7 10)
theorem t199090_ok : checkTreeNode 11 72 13 [5,1,0,2,9,8,10,12,4,3] [] [] t199090 = true := by
  decide +kernel
def t199089 : CertTree := (.conflictDup 0 3 5 7)
theorem t199089_ok : checkTreeNode 11 72 13 [5,1,12,2,9,8,10,0,4,3] [] [] t199089 = true := by
  decide +kernel
def t199088 : CertTree := (.dual 10 [(1,p 0x54a41c420c34518828c2)] [])
theorem t199088_ok : checkTreeNode 11 72 13 [5,1,0,2,9,8,10,0,4,3] [12] [] t199088 = true := by
  decide +kernel
def t199087 : CertTree := (.conflictDup 4 6 6 8)
theorem t199087_ok : checkTreeNode 11 72 13 [5,1,0,2,8,12,11,9,4,3] [] [] t199087 = true := by
  decide +kernel
def t199086 : CertTree := (.conflictDup 1 3 7 9)
theorem t199086_ok : checkTreeNode 11 72 13 [5,1,12,2,8,0,11,9,4,3] [] [] t199086 = true := by
  decide +kernel
def t199085 : CertTree := (.dual 7 [(1,p 0x44731439882c418820c2)] [])
theorem t199085_ok : checkTreeNode 11 72 13 [5,1,0,2,8,0,11,9,4,3] [12] [] t199085 = true := by
  decide +kernel
def t199084 : CertTree := (.conflictDup 3 6 6 8)
theorem t199084_ok : checkTreeNode 11 72 13 [5,1,0,2,8,11,12,9,4,3] [] [] t199084 = true := by
  decide +kernel
def t199083 : CertTree := (.conflictDup 1 3 7 9)
theorem t199083_ok : checkTreeNode 11 72 13 [5,1,12,2,8,11,0,9,4,3] [] [] t199083 = true := by
  decide +kernel
def t199082 : CertTree := (.dual 10 [(1,p 0xa90730739439c834518828c2)] [])
theorem t199082_ok : checkTreeNode 11 72 13 [5,1,0,2,8,11,0,9,4,3] [12] [] t199082 = true := by
  decide +kernel
def t199081 : CertTree := (.conflictDup 4 6 6 8)
theorem t199081_ok : checkTreeNode 11 72 13 [5,1,0,2,8,12,9,11,4,3] [] [] t199081 = true := by
  decide +kernel
def t199080 : CertTree := (.conflictDup 0 3 7 10)
theorem t199080_ok : checkTreeNode 11 72 13 [5,1,12,2,8,0,9,11,4,3] [] [] t199080 = true := by
  decide +kernel
def t199079 : CertTree := (.dual 7 [(1,p 0x44731439882c418820c2)] [])
theorem t199079_ok : checkTreeNode 11 72 13 [5,1,0,2,8,0,9,11,4,3] [12] [] t199079 = true := by
  decide +kernel
def t199078 : CertTree := (.conflictDup 4 6 7 10)
theorem t199078_ok : checkTreeNode 11 72 13 [5,1,0,2,8,11,9,12,4,3] [] [] t199078 = true := by
  decide +kernel
def t199077 : CertTree := (.conflictDup 0 4 5 7)
theorem t199077_ok : checkTreeNode 11 72 13 [5,1,12,2,8,11,9,0,4,3] [] [] t199077 = true := by
  decide +kernel
def t199076 : CertTree := (.dual 10 [(1,p 0x54a41c420c34518828c2)] [])
theorem t199076_ok : checkTreeNode 11 72 13 [5,1,0,2,8,11,9,0,4,3] [12] [] t199076 = true := by
  decide +kernel
def t199075 : CertTree := (.branch false t215767 [(2,t215768)])
theorem t199075_ok : checkTreeNode 11 72 13 [5,1,0,2,8,9,12,11,4,3] [] [] t199075 = true := by
  dsimp only [t199075, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t215767_ok,t215768_ok]
  decide +kernel
def t199074 : CertTree := (.conflictDup 0 3 7 10)
theorem t199074_ok : checkTreeNode 11 72 13 [5,1,12,2,8,9,0,11,4,3] [] [] t199074 = true := by
  decide +kernel
def t199073 : CertTree := (.dual 10 [(1,p 0xa90730739439c834518828c2)] [])
theorem t199073_ok : checkTreeNode 11 72 13 [5,1,0,2,8,9,0,11,4,3] [12] [] t199073 = true := by
  decide +kernel
def t199072 : CertTree := (.conflictDup 3 6 7 10)
theorem t199072_ok : checkTreeNode 11 72 13 [5,1,0,2,8,9,11,12,4,3] [] [] t199072 = true := by
  decide +kernel
def t199071 : CertTree := (.conflictDup 0 4 5 7)
theorem t199071_ok : checkTreeNode 11 72 13 [5,1,12,2,8,9,11,0,4,3] [] [] t199071 = true := by
  decide +kernel
def t199070 : CertTree := (.dual 10 [(1,p 0x54a41c420c34518828c2)] [])
theorem t199070_ok : checkTreeNode 11 72 13 [5,1,0,2,8,9,11,0,4,3] [12] [] t199070 = true := by
  decide +kernel
def t171788 : CertTree := (.dual 4 [(1,p 0xd18a41220c4)] [])
theorem t171788_ok : checkTreeNode 11 72 12 [8,1,0,2,0,5,11,6,4,3] [] [] t171788 = true := by
  decide +kernel
def t171787 : CertTree := (.conflictDup 3 5 7 10)
theorem t171787_ok : checkTreeNode 11 72 12 [8,1,0,2,11,5,0,6,4,3] [] [] t171787 = true := by
  decide +kernel
def t171786 : CertTree := (.conflictDup 2 4 7 10)
theorem t171786_ok : checkTreeNode 11 72 12 [8,1,11,2,0,5,0,6,4,3] [] [] t171786 = true := by
  decide +kernel
def t171785 : CertTree := (.dual 30 [(1,p 0x1528e622394834518828c2),(2,p 0x1520e61e31482c418820c2),(2,p 0xf1ce61a29481c318818c2),(1,p 0x739c294a)] [])
theorem t171785_ok : checkTreeNode 11 72 12 [8,1,0,2,0,5,0,6,4,3] [11] [] t171785 = true := by
  decide +kernel
def t171784 : CertTree := (.conflictDup 4 6 6 9)
theorem t171784_ok : checkTreeNode 11 72 12 [5,1,0,2,11,10,9,8,4,3] [] [] t171784 = true := by
  decide +kernel
def t171783 : CertTree := (.conflictDup 1 3 7 9)
theorem t171783_ok : checkTreeNode 11 72 12 [5,1,11,2,0,10,9,8,4,3] [] [] t171783 = true := by
  decide +kernel
def t171782 : CertTree := (.dual 30 [(1,p 0x22394834518828c2),(2,p 0x1e31482c418820c2),(2,p 0x1a29481c318818c2),(1,p 0x294a)] [])
theorem t171782_ok : checkTreeNode 11 72 12 [5,1,0,2,0,10,9,8,4,3] [11] [] t171782 = true := by
  decide +kernel
def t171781 : CertTree := (.conflictDup 3 6 6 9)
theorem t171781_ok : checkTreeNode 11 72 12 [5,1,0,2,11,9,10,8,4,3] [] [] t171781 = true := by
  decide +kernel
def t171780 : CertTree := (.conflictDup 1 3 7 9)
theorem t171780_ok : checkTreeNode 11 72 12 [5,1,11,2,0,9,10,8,4,3] [] [] t171780 = true := by
  decide +kernel
def t171779 : CertTree := (.dual 30 [(1,p 0x22394834518828c2),(2,p 0x1e31482c418820c2),(2,p 0x1a29481c318818c2),(1,p 0x294a)] [])
theorem t171779_ok : checkTreeNode 11 72 12 [5,1,0,2,0,9,10,8,4,3] [11] [] t171779 = true := by
  decide +kernel
def t171778 : CertTree := (.advance 7 9 t199098)
theorem t171778_ok : checkTreeNode 11 72 12 [5,1,0,2,9,0,10,8,4,3] [] [] t171778 = true := by
  dsimp only [t171778, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t199098_ok]
  decide +kernel
def t171777 : CertTree := (.advance 7 9 t199097)
theorem t171777_ok : checkTreeNode 11 72 12 [5,1,0,2,9,10,0,8,4,3] [] [] t171777 = true := by
  dsimp only [t171777, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t199097_ok]
  decide +kernel
def t171776 : CertTree := (.conflictDup 3 5 7 9)
theorem t171776_ok : checkTreeNode 11 72 12 [5,1,0,2,11,10,8,9,4,3] [] [] t171776 = true := by
  decide +kernel
def t171775 : CertTree := (.conflictDup 2 4 7 9)
theorem t171775_ok : checkTreeNode 11 72 12 [5,1,11,2,0,10,8,9,4,3] [] [] t171775 = true := by
  decide +kernel
def t171774 : CertTree := (.dual 30 [(1,p 0x22394834518828c2),(2,p 0x1e31482c418820c2),(2,p 0x1a29481c318818c2),(1,p 0x294a)] [])
theorem t171774_ok : checkTreeNode 11 72 12 [5,1,0,2,0,10,8,9,4,3] [11] [] t171774 = true := by
  decide +kernel
def t171773 : CertTree := (.conflictDup 4 6 6 9)
theorem t171773_ok : checkTreeNode 11 72 12 [5,1,0,2,10,11,8,9,4,3] [] [] t171773 = true := by
  decide +kernel
def t171772 : CertTree := (.conflictDup 2 4 7 9)
theorem t171772_ok : checkTreeNode 11 72 12 [5,1,11,2,10,0,8,9,4,3] [] [] t171772 = true := by
  decide +kernel
def t171771 : CertTree := (.dual 30 [(1,p 0x548314398834518828c2),(2,p 0x44731431882c418820c2),(2,p 0x1e318a1c318818c2),(1,p 0x318c)] [])
theorem t171771_ok : checkTreeNode 11 72 12 [5,1,0,2,10,0,8,9,4,3] [11] [] t171771 = true := by
  decide +kernel
def t171770 : CertTree := (.conflictDup 4 6 6 8)
theorem t171770_ok : checkTreeNode 11 72 12 [5,1,0,2,10,9,8,11,4,3] [] [] t171770 = true := by
  decide +kernel
def t171769 : CertTree := (.conflictDup 0 3 5 7)
theorem t171769_ok : checkTreeNode 11 72 12 [5,1,11,2,10,9,8,0,4,3] [] [] t171769 = true := by
  decide +kernel
def t171768 : CertTree := (.dual 9 [(1,p 0x54a41c4a0c2c518828c2)] [])
theorem t171768_ok : checkTreeNode 11 72 12 [5,1,0,2,10,9,8,0,4,3] [11] [] t171768 = true := by
  decide +kernel
def t171767 : CertTree := (.branch false t199094 [(2,t199095),(5,t199096)])
theorem t171767_ok : checkTreeNode 11 72 12 [5,1,0,2,9,0,8,10,4,3] [] [] t171767 = true := by
  dsimp only [t171767, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t199094_ok,t199095_ok,t199096_ok]
  decide +kernel
def t171766 : CertTree := (.branch false t199091 [(2,t199092),(7,t199093)])
theorem t171766_ok : checkTreeNode 11 72 12 [5,1,0,2,9,10,8,0,4,3] [] [] t171766 = true := by
  dsimp only [t171766, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t199091_ok,t199092_ok,t199093_ok]
  decide +kernel
def t171765 : CertTree := (.conflictDup 3 5 7 9)
theorem t171765_ok : checkTreeNode 11 72 12 [5,1,0,2,11,8,10,9,4,3] [] [] t171765 = true := by
  decide +kernel
def t171764 : CertTree := (.conflictDup 2 4 7 9)
theorem t171764_ok : checkTreeNode 11 72 12 [5,1,11,2,0,8,10,9,4,3] [] [] t171764 = true := by
  decide +kernel
def t171763 : CertTree := (.dual 30 [(1,p 0x22394834518828c2),(2,p 0x1e31482c418820c2),(2,p 0x1a29481c318818c2),(1,p 0x294a)] [])
theorem t171763_ok : checkTreeNode 11 72 12 [5,1,0,2,0,8,10,9,4,3] [11] [] t171763 = true := by
  decide +kernel
def t171762 : CertTree := (.conflictDup 3 6 6 8)
theorem t171762_ok : checkTreeNode 11 72 12 [5,1,0,2,10,8,11,9,4,3] [] [] t171762 = true := by
  decide +kernel
def t171761 : CertTree := (.conflictDup 2 4 7 9)
theorem t171761_ok : checkTreeNode 11 72 12 [5,1,11,2,10,8,0,9,4,3] [] [] t171761 = true := by
  decide +kernel
def t171760 : CertTree := (.dual 30 [(1,p 0xa94730839439c834518828c2),(2,p 0x54839839ca2c418820c2),(2,p 0x1e39cc1c318818c2),(1,p 0x39ce)] [])
theorem t171760_ok : checkTreeNode 11 72 12 [5,1,0,2,10,8,0,9,4,3] [11] [] t171760 = true := by
  decide +kernel
def t171759 : CertTree := (.conflictDup 4 6 7 10)
theorem t171759_ok : checkTreeNode 11 72 12 [5,1,0,2,10,8,9,11,4,3] [] [] t171759 = true := by
  decide +kernel
def t171758 : CertTree := (.conflictDup 0 3 5 7)
theorem t171758_ok : checkTreeNode 11 72 12 [5,1,11,2,10,8,9,0,4,3] [] [] t171758 = true := by
  decide +kernel
def t171757 : CertTree := (.dual 30 [(1,p 0xa94838a418420a34518828c2),(2,p 0x54a41c420c2c418820c2),(2,p 0x52101c318818c2)] [])
theorem t171757_ok : checkTreeNode 11 72 12 [5,1,0,2,10,8,9,0,4,3] [11] [] t171757 = true := by
  decide +kernel
def t171756 : CertTree := (.branch false t199088 [(2,t199089),(7,t199090)])
theorem t171756_ok : checkTreeNode 11 72 12 [5,1,0,2,9,8,10,0,4,3] [] [] t171756 = true := by
  dsimp only [t171756, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t199088_ok,t199089_ok,t199090_ok]
  decide +kernel
def t171755 : CertTree := (.branch false t199085 [(2,t199086),(5,t199087)])
theorem t171755_ok : checkTreeNode 11 72 12 [5,1,0,2,8,0,11,9,4,3] [] [] t171755 = true := by
  dsimp only [t171755, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t199085_ok,t199086_ok,t199087_ok]
  decide +kernel
def t171754 : CertTree := (.branch false t199082 [(2,t199083),(6,t199084)])
theorem t171754_ok : checkTreeNode 11 72 12 [5,1,0,2,8,11,0,9,4,3] [] [] t171754 = true := by
  dsimp only [t171754, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t199082_ok,t199083_ok,t199084_ok]
  decide +kernel
def t171753 : CertTree := (.conflictDup 2 4 7 9)
theorem t171753_ok : checkTreeNode 11 72 12 [5,1,11,2,8,0,0,9,4,3] [] [] t171753 = true := by
  decide +kernel
def t171752 : CertTree := (.dual 30 [(1,p 0x15548314398834518828c2),(2,p 0x1544731431882c418820c2),(2,p 0x79e318a1c318818c2),(1,p 0x1e318c)] [])
theorem t171752_ok : checkTreeNode 11 72 12 [5,1,0,2,8,0,0,9,4,3] [11] [] t171752 = true := by
  decide +kernel
def t171751 : CertTree := (.branch false t199079 [(2,t199080),(5,t199081)])
theorem t171751_ok : checkTreeNode 11 72 12 [5,1,0,2,8,0,9,11,4,3] [] [] t171751 = true := by
  dsimp only [t171751, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t199079_ok,t199080_ok,t199081_ok]
  decide +kernel
def t171750 : CertTree := (.branch false t199076 [(2,t199077),(7,t199078)])
theorem t171750_ok : checkTreeNode 11 72 12 [5,1,0,2,8,11,9,0,4,3] [] [] t171750 = true := by
  dsimp only [t171750, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t199076_ok,t199077_ok,t199078_ok]
  decide +kernel
def t171749 : CertTree := (.dual 10003 [(1429,p 0x2a520e4473143188),(1428,p 0x318c)] [])
theorem t171749_ok : checkTreeNode 11 72 12 [5,1,11,2,8,0,9,0,4,3] [] [] t171749 = true := by
  decide +kernel
def t171748 : CertTree := (.dual 10003 [(1429,p 0x2a520e3c731439882c418820c2),(1428,p 0x8420318c)] [])
theorem t171748_ok : checkTreeNode 11 72 12 [5,1,0,2,8,0,9,0,4,3] [11] [] t171748 = true := by
  decide +kernel
def t171747 : CertTree := (.branch false t199073 [(2,t199074),(6,t199075)])
theorem t171747_ok : checkTreeNode 11 72 12 [5,1,0,2,8,9,0,11,4,3] [] [] t171747 = true := by
  dsimp only [t171747, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t199073_ok,t199074_ok,t199075_ok]
  decide +kernel
def t171746 : CertTree := (.branch false t199070 [(2,t199071),(7,t199072)])
theorem t171746_ok : checkTreeNode 11 72 12 [5,1,0,2,8,9,11,0,4,3] [] [] t171746 = true := by
  dsimp only [t171746, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t199070_ok,t199071_ok,t199072_ok]
  decide +kernel
def t171745 : CertTree := (.conflictDup 0 3 4 6)
theorem t171745_ok : checkTreeNode 11 72 12 [5,1,11,2,8,9,0,0,4,3] [] [] t171745 = true := by
  decide +kernel
def t171744 : CertTree := (.dual 30 [(1,p 0x2aa94730839439c834518828c2),(2,p 0x1554839839ca2c418820c2),(2,p 0xa9e39cc1c318818c2),(1,p 0x39ce)] [])
theorem t171744_ok : checkTreeNode 11 72 12 [5,1,0,2,8,9,0,0,4,3] [11] [] t171744 = true := by
  decide +kernel
def t136358 : CertTree := (.branch false t171785 [(2,t171786),(4,t171787),(6,t171788)])
theorem t136358_ok : checkTreeNode 11 72 11 [8,1,0,2,0,5,0,6,4,3] [] [] t136358 = true := by
  dsimp only [t136358, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t171785_ok,t171786_ok,t171787_ok,t171788_ok]
  decide +kernel
def t136357 : CertTree := (.branch false t171782 [(2,t171783),(4,t171784)])
theorem t136357_ok : checkTreeNode 11 72 11 [5,1,0,2,0,10,9,8,4,3] [] [] t136357 = true := by
  dsimp only [t136357, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t171782_ok,t171783_ok,t171784_ok]
  decide +kernel
def t136356 : CertTree := (.conflictDup 3 5 7 9)
theorem t136356_ok : checkTreeNode 11 72 11 [5,1,0,2,10,0,9,8,4,3] [] [] t136356 = true := by
  decide +kernel
def t136355 : CertTree := (.conflictDup 2 4 7 9)
theorem t136355_ok : checkTreeNode 11 72 11 [5,1,10,2,0,0,9,8,4,3] [] [] t136355 = true := by
  decide +kernel
def t136354 : CertTree := (.dual 30 [(1,p 0xaa2394834518828c2),(2,p 0x89e31482c418820c2),(2,p 0x79a29481c318818c2),(1,p 0x1a294a)] [])
theorem t136354_ok : checkTreeNode 11 72 11 [5,1,0,2,0,0,9,8,4,3] [10] [] t136354 = true := by
  decide +kernel
def t136353 : CertTree := (.branch false t171779 [(2,t171780),(4,t171781)])
theorem t136353_ok : checkTreeNode 11 72 11 [5,1,0,2,0,9,10,8,4,3] [] [] t136353 = true := by
  dsimp only [t136353, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t171779_ok,t171780_ok,t171781_ok]
  decide +kernel
def t136352 : CertTree := (.conflictDup 3 5 7 9)
theorem t136352_ok : checkTreeNode 11 72 11 [5,1,0,2,10,9,0,8,4,3] [] [] t136352 = true := by
  decide +kernel
def t136351 : CertTree := (.conflictDup 2 4 7 9)
theorem t136351_ok : checkTreeNode 11 72 11 [5,1,10,2,0,9,0,8,4,3] [] [] t136351 = true := by
  decide +kernel
def t136350 : CertTree := (.dual 30 [(1,p 0x1528e622394834518828c2),(2,p 0x1520e61e31482c418820c2),(2,p 0xf1ce61a29481c318818c2),(1,p 0x739c294a)] [])
theorem t136350_ok : checkTreeNode 11 72 11 [5,1,0,2,0,9,0,8,4,3] [10] [] t136350 = true := by
  decide +kernel
def t136349 : CertTree := (.advance 3 5 t171778)
theorem t136349_ok : checkTreeNode 11 72 11 [5,1,0,2,9,0,10,8,4,3] [] [] t136349 = true := by
  dsimp only [t136349, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t171778_ok]
  decide +kernel
def t136348 : CertTree := (.advance 3 5 t171777)
theorem t136348_ok : checkTreeNode 11 72 11 [5,1,0,2,9,10,0,8,4,3] [] [] t136348 = true := by
  dsimp only [t136348, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t171777_ok]
  decide +kernel
def t136347 : CertTree := (.conflictDup 2 4 7 9)
theorem t136347_ok : checkTreeNode 11 72 11 [5,1,10,2,9,0,0,8,4,3] [] [] t136347 = true := by
  decide +kernel
def t136346 : CertTree := (.dual 30 [(1,p 0x15548314398834518828c2),(2,p 0x1544731431882c418820c2),(2,p 0x79e318a1c318818c2),(1,p 0x1e318c)] [])
theorem t136346_ok : checkTreeNode 11 72 11 [5,1,0,2,9,0,0,8,4,3] [10] [] t136346 = true := by
  decide +kernel
def t136345 : CertTree := (.branch false t171774 [(2,t171775),(4,t171776)])
theorem t136345_ok : checkTreeNode 11 72 11 [5,1,0,2,0,10,8,9,4,3] [] [] t136345 = true := by
  dsimp only [t136345, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t171774_ok,t171775_ok,t171776_ok]
  decide +kernel
def t136344 : CertTree := (.branch false t171771 [(2,t171772),(5,t171773)])
theorem t136344_ok : checkTreeNode 11 72 11 [5,1,0,2,10,0,8,9,4,3] [] [] t136344 = true := by
  dsimp only [t136344, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t171771_ok,t171772_ok,t171773_ok]
  decide +kernel
def t136343 : CertTree := (.conflictDup 0 3 7 10)
theorem t136343_ok : checkTreeNode 11 72 11 [5,1,10,2,0,0,8,9,4,3] [] [] t136343 = true := by
  decide +kernel
def t136342 : CertTree := (.dual 30 [(1,p 0xaa2394834518828c2),(2,p 0x89e31482c418820c2),(2,p 0x79a29481c318818c2),(1,p 0x1a294a)] [])
theorem t136342_ok : checkTreeNode 11 72 11 [5,1,0,2,0,0,8,9,4,3] [10] [] t136342 = true := by
  decide +kernel
def t136341 : CertTree := (.conflictDup 5 7 7 10)
theorem t136341_ok : checkTreeNode 11 72 11 [5,1,0,2,0,9,8,10,4,3] [] [] t136341 = true := by
  decide +kernel
def t136340 : CertTree := (.branch false t171768 [(2,t171769),(7,t171770)])
theorem t136340_ok : checkTreeNode 11 72 11 [5,1,0,2,10,9,8,0,4,3] [] [] t136340 = true := by
  dsimp only [t136340, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t171768_ok,t171769_ok,t171770_ok]
  decide +kernel
def t136339 : CertTree := (.dual 4 [(1,p 0x1521071a3148)] [])
theorem t136339_ok : checkTreeNode 11 72 11 [5,1,10,2,0,9,8,0,4,3] [] [] t136339 = true := by
  decide +kernel
def t136338 : CertTree := (.dual 30 [(1,p 0x2a520e290622394834518828c2),(2,p 0x2a520e21061e31482c418820c2),(2,p 0x29081a29481c318818c2),(1,p 0x294a)] [])
theorem t136338_ok : checkTreeNode 11 72 11 [5,1,0,2,0,9,8,0,4,3] [10] [] t136338 = true := by
  decide +kernel
def t136337 : CertTree := (.advance 3 5 t171767)
theorem t136337_ok : checkTreeNode 11 72 11 [5,1,0,2,9,0,8,10,4,3] [] [] t136337 = true := by
  dsimp only [t136337, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t171767_ok]
  decide +kernel
def t136336 : CertTree := (.advance 3 5 t171766)
theorem t136336_ok : checkTreeNode 11 72 11 [5,1,0,2,9,10,8,0,4,3] [] [] t136336 = true := by
  dsimp only [t136336, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t171766_ok]
  decide +kernel
def t136335 : CertTree := (.conflictDup 1 3 3 5)
theorem t136335_ok : checkTreeNode 11 72 11 [5,1,10,2,9,0,8,0,4,3] [] [] t136335 = true := by
  decide +kernel
def t136334 : CertTree := (.dual 30 [(1,p 0x2a520e548314398834518828c2),(2,p 0x2a520e44731431882c418820c2),(2,p 0x29081e318a1c318818c2),(1,p 0x318c)] [])
theorem t136334_ok : checkTreeNode 11 72 11 [5,1,0,2,9,0,8,0,4,3] [10] [] t136334 = true := by
  decide +kernel
def t136333 : CertTree := (.branch false t171763 [(2,t171764),(4,t171765)])
theorem t136333_ok : checkTreeNode 11 72 11 [5,1,0,2,0,8,10,9,4,3] [] [] t136333 = true := by
  dsimp only [t136333, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t171763_ok,t171764_ok,t171765_ok]
  decide +kernel
def t136332 : CertTree := (.branch false t171760 [(2,t171761),(6,t171762)])
theorem t136332_ok : checkTreeNode 11 72 11 [5,1,0,2,10,8,0,9,4,3] [] [] t136332 = true := by
  dsimp only [t136332, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t171760_ok,t171761_ok,t171762_ok]
  decide +kernel
def t136331 : CertTree := (.conflictDup 0 3 7 10)
theorem t136331_ok : checkTreeNode 11 72 11 [5,1,10,2,0,8,0,9,4,3] [] [] t136331 = true := by
  decide +kernel
def t136330 : CertTree := (.dual 30 [(1,p 0x1528e622394834518828c2),(2,p 0x1520e61e31482c418820c2),(2,p 0xf1ce61a29481c318818c2),(1,p 0x739c294a)] [])
theorem t136330_ok : checkTreeNode 11 72 11 [5,1,0,2,0,8,0,9,4,3] [10] [] t136330 = true := by
  decide +kernel
def t136329 : CertTree := (.conflictDup 5 7 7 10)
theorem t136329_ok : checkTreeNode 11 72 11 [5,1,0,2,0,8,9,10,4,3] [] [] t136329 = true := by
  decide +kernel
def t136328 : CertTree := (.branch false t171757 [(2,t171758),(7,t171759)])
theorem t136328_ok : checkTreeNode 11 72 11 [5,1,0,2,10,8,9,0,4,3] [] [] t136328 = true := by
  dsimp only [t136328, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t171757_ok,t171758_ok,t171759_ok]
  decide +kernel
def t136327 : CertTree := (.dual 4 [(1,p 0x1521071a3148)] [])
theorem t136327_ok : checkTreeNode 11 72 11 [5,1,10,2,0,8,9,0,4,3] [] [] t136327 = true := by
  decide +kernel
def t136326 : CertTree := (.dual 30 [(1,p 0x2a520e290622394834518828c2),(2,p 0x2a520e21061e31482c418820c2),(2,p 0x29081a29481c318818c2),(1,p 0x294a)] [])
theorem t136326_ok : checkTreeNode 11 72 11 [5,1,0,2,0,8,9,0,4,3] [10] [] t136326 = true := by
  decide +kernel
def t136325 : CertTree := (.conflictDup 4 6 7 10)
theorem t136325_ok : checkTreeNode 11 72 11 [5,1,0,2,9,8,0,10,4,3] [] [] t136325 = true := by
  decide +kernel
def t136324 : CertTree := (.advance 3 5 t171756)
theorem t136324_ok : checkTreeNode 11 72 11 [5,1,0,2,9,8,10,0,4,3] [] [] t136324 = true := by
  dsimp only [t136324, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t171756_ok]
  decide +kernel
def t136323 : CertTree := (.conflictDup 1 3 3 5)
theorem t136323_ok : checkTreeNode 11 72 11 [5,1,10,2,9,8,0,0,4,3] [] [] t136323 = true := by
  decide +kernel
def t136322 : CertTree := (.dual 30 [(1,p 0x2aa94730839439c834518828c2),(2,p 0x1554839839ca2c418820c2),(2,p 0xa9e39cc1c318818c2),(1,p 0x39ce)] [])
theorem t136322_ok : checkTreeNode 11 72 11 [5,1,0,2,9,8,0,0,4,3] [10] [] t136322 = true := by
  decide +kernel
def t136321 : CertTree := (.branch false t171752 [(2,t171753),(5,t171754),(6,t171755)])
theorem t136321_ok : checkTreeNode 11 72 11 [5,1,0,2,8,0,0,9,4,3] [] [] t136321 = true := by
  dsimp only [t136321, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t171752_ok,t171753_ok,t171754_ok,t171755_ok]
  decide +kernel
def t136320 : CertTree := (.branch false t171748 [(2,t171749),(5,t171750),(7,t171751)])
theorem t136320_ok : checkTreeNode 11 72 11 [5,1,0,2,8,0,9,0,4,3] [] [] t136320 = true := by
  dsimp only [t136320, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t171748_ok,t171749_ok,t171750_ok,t171751_ok]
  decide +kernel
def t136319 : CertTree := (.branch false t171744 [(2,t171745),(6,t171746),(7,t171747)])
theorem t136319_ok : checkTreeNode 11 72 11 [5,1,0,2,8,9,0,0,4,3] [] [] t136319 = true := by
  dsimp only [t136319, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t171744_ok,t171745_ok,t171746_ok,t171747_ok]
  decide +kernel
def t97502 : CertTree := (.advance 7 9 t136358)
theorem t97502_ok : checkTreeNode 11 72 10 [8,1,0,2,0,5,0,6,4,3] [] [] t97502 = true := by
  dsimp only [t97502, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t136358_ok]
  decide +kernel
def t97501 : CertTree := (.branch false t136354 [(2,t136355),(4,t136356),(5,t136357)])
theorem t97501_ok : checkTreeNode 11 72 10 [5,1,0,2,0,0,9,8,4,3] [] [] t97501 = true := by
  dsimp only [t97501, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t136354_ok,t136355_ok,t136356_ok,t136357_ok]
  decide +kernel
def t97500 : CertTree := (.branch false t136350 [(2,t136351),(4,t136352),(6,t136353)])
theorem t97500_ok : checkTreeNode 11 72 10 [5,1,0,2,0,9,0,8,4,3] [] [] t97500 = true := by
  dsimp only [t97500, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t136350_ok,t136351_ok,t136352_ok,t136353_ok]
  decide +kernel
def t97499 : CertTree := (.branch false t136346 [(2,t136347),(5,t136348),(6,t136349)])
theorem t97499_ok : checkTreeNode 11 72 10 [5,1,0,2,9,0,0,8,4,3] [] [] t97499 = true := by
  dsimp only [t97499, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t136346_ok,t136347_ok,t136348_ok,t136349_ok]
  decide +kernel
def t97498 : CertTree := (.conflictDup 0 3 7 10)
theorem t97498_ok : checkTreeNode 11 72 10 [5,1,9,2,0,0,0,8,4,3] [] [] t97498 = true := by
  decide +kernel
def t97497 : CertTree := (.dual 30 [(1,p 0x2aaa2394834518828c2),(2,p 0x2a89e31482c418820c2),(2,p 0x1e79a29481c318818c2),(1,p 0x79a294a)] [])
theorem t97497_ok : checkTreeNode 11 72 10 [5,1,0,2,0,0,0,8,4,3] [9] [] t97497 = true := by
  decide +kernel
def t97496 : CertTree := (.branch false t136342 [(2,t136343),(4,t136344),(5,t136345)])
theorem t97496_ok : checkTreeNode 11 72 10 [5,1,0,2,0,0,8,9,4,3] [] [] t97496 = true := by
  dsimp only [t97496, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t136342_ok,t136343_ok,t136344_ok,t136345_ok]
  decide +kernel
def t97495 : CertTree := (.branch false t136338 [(2,t136339),(4,t136340),(7,t136341)])
theorem t97495_ok : checkTreeNode 11 72 10 [5,1,0,2,0,9,8,0,4,3] [] [] t97495 = true := by
  dsimp only [t97495, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t136338_ok,t136339_ok,t136340_ok,t136341_ok]
  decide +kernel
def t97494 : CertTree := (.branch false t136334 [(2,t136335),(5,t136336),(7,t136337)])
theorem t97494_ok : checkTreeNode 11 72 10 [5,1,0,2,9,0,8,0,4,3] [] [] t97494 = true := by
  dsimp only [t97494, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t136334_ok,t136335_ok,t136336_ok,t136337_ok]
  decide +kernel
def t97493 : CertTree := (.dual 2 [(2,p 0x21081a294a)] [])
theorem t97493_ok : checkTreeNode 11 72 10 [5,1,9,2,0,0,8,0,4,3] [] [] t97493 = true := by
  decide +kernel
def t97492 : CertTree := (.dual 30 [(1,p 0x54a41caa2394834518828c2),(2,p 0x54a41c89e31482c418820c2),(2,p 0xa42079a29481c318818c2),(1,p 0x1a294a)] [])
theorem t97492_ok : checkTreeNode 11 72 10 [5,1,0,2,0,0,8,0,4,3] [9] [] t97492 = true := by
  decide +kernel
def t97491 : CertTree := (.branch false t136330 [(2,t136331),(4,t136332),(6,t136333)])
theorem t97491_ok : checkTreeNode 11 72 10 [5,1,0,2,0,8,0,9,4,3] [] [] t97491 = true := by
  dsimp only [t97491, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t136330_ok,t136331_ok,t136332_ok,t136333_ok]
  decide +kernel
def t97490 : CertTree := (.branch false t136326 [(2,t136327),(4,t136328),(7,t136329)])
theorem t97490_ok : checkTreeNode 11 72 10 [5,1,0,2,0,8,9,0,4,3] [] [] t97490 = true := by
  dsimp only [t97490, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t136326_ok,t136327_ok,t136328_ok,t136329_ok]
  decide +kernel
def t97489 : CertTree := (.branch false t136322 [(2,t136323),(6,t136324),(7,t136325)])
theorem t97489_ok : checkTreeNode 11 72 10 [5,1,0,2,9,8,0,0,4,3] [] [] t97489 = true := by
  dsimp only [t97489, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t136322_ok,t136323_ok,t136324_ok,t136325_ok]
  decide +kernel
def t97488 : CertTree := (.dual 2 [(2,p 0x44739c294a)] [])
theorem t97488_ok : checkTreeNode 11 72 10 [5,1,9,2,0,8,0,0,4,3] [] [] t97488 = true := by
  decide +kernel
def t97487 : CertTree := (.dual 30 [(1,p 0x55528e622394834518828c2),(2,p 0x55520e61e31482c418820c2),(2,p 0x54f1ce61a29481c318818c2),(1,p 0x739c294a)] [])
theorem t97487_ok : checkTreeNode 11 72 10 [5,1,0,2,0,8,0,0,4,3] [9] [] t97487 = true := by
  decide +kernel
def t97486 : CertTree := (.advance 3 5 t136321)
theorem t97486_ok : checkTreeNode 11 72 10 [5,1,0,2,8,0,0,9,4,3] [] [] t97486 = true := by
  dsimp only [t97486, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t136321_ok]
  decide +kernel
def t97485 : CertTree := (.advance 3 5 t136320)
theorem t97485_ok : checkTreeNode 11 72 10 [5,1,0,2,8,0,9,0,4,3] [] [] t97485 = true := by
  dsimp only [t97485, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t136320_ok]
  decide +kernel
def t97484 : CertTree := (.advance 3 5 t136319)
theorem t97484_ok : checkTreeNode 11 72 10 [5,1,0,2,8,9,0,0,4,3] [] [] t97484 = true := by
  dsimp only [t97484, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t136319_ok]
  decide +kernel
def t97483 : CertTree := (.conflictDup 1 3 3 5)
theorem t97483_ok : checkTreeNode 11 72 10 [5,1,9,2,8,0,0,0,4,3] [] [] t97483 = true := by
  decide +kernel
def t97482 : CertTree := (.dual 30 [(1,p 0x555548314398834518828c2),(2,p 0x55544731431882c418820c2),(2,p 0x2a79e318a1c318818c2),(1,p 0x1e318c)] [])
theorem t97482_ok : checkTreeNode 11 72 10 [5,1,0,2,8,0,0,0,4,3] [9] [] t97482 = true := by
  decide +kernel
def t59726 : CertTree := (.conflictDup 5 7 7 10)
theorem t59726_ok : checkTreeNode 11 72 9 [0,1,0,2,0,5,8,6,4,3] [] [] t59726 = true := by
  decide +kernel
def t59725 : CertTree := (.conflictDup 4 6 7 10)
theorem t59725_ok : checkTreeNode 11 72 9 [0,1,0,2,8,5,0,6,4,3] [] [] t59725 = true := by
  decide +kernel
def t59724 : CertTree := (.conflictDup 2 4 7 9)
theorem t59724_ok : checkTreeNode 11 72 9 [0,1,8,2,0,5,0,6,4,3] [] [] t59724 = true := by
  decide +kernel
def t59723 : CertTree := (.advance 0 2 t97502)
theorem t59723_ok : checkTreeNode 11 72 9 [8,1,0,2,0,5,0,6,4,3] [] [] t59723 = true := by
  dsimp only [t59723, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t97502_ok]
  decide +kernel
def t59722 : CertTree := (.dual 30 [(1,p 0x2a51cc44729068a310b),(2,p 0x2a41cc3c62905883109),(2,p 0x1e39cc3452903863107),(1,p 0x1ce70a5285),(9,p 0x3)] [])
theorem t59722_ok : checkTreeNode 11 72 9 [0,1,0,2,0,5,0,6,4,3] [8] [] t59722 = true := by
  decide +kernel
def t59721 : CertTree := (.branch false t97497 [(2,t97498),(4,t97499),(5,t97500),(6,t97501)])
theorem t59721_ok : checkTreeNode 11 72 9 [5,1,0,2,0,0,0,8,4,3] [] [] t59721 = true := by
  dsimp only [t59721, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t97497_ok,t97498_ok,t97499_ok,t97500_ok,t97501_ok]
  decide +kernel
def t59720 : CertTree := (.branch false t97492 [(2,t97493),(4,t97494),(5,t97495),(7,t97496)])
theorem t59720_ok : checkTreeNode 11 72 9 [5,1,0,2,0,0,8,0,4,3] [] [] t59720 = true := by
  dsimp only [t59720, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t97492_ok,t97493_ok,t97494_ok,t97495_ok,t97496_ok]
  decide +kernel
def t59719 : CertTree := (.branch false t97487 [(2,t97488),(4,t97489),(6,t97490),(7,t97491)])
theorem t59719_ok : checkTreeNode 11 72 9 [5,1,0,2,0,8,0,0,4,3] [] [] t59719 = true := by
  dsimp only [t59719, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t97487_ok,t97488_ok,t97489_ok,t97490_ok,t97491_ok]
  decide +kernel
def t59718 : CertTree := (.branch false t97482 [(2,t97483),(5,t97484),(6,t97485),(7,t97486)])
theorem t59718_ok : checkTreeNode 11 72 9 [5,1,0,2,8,0,0,0,4,3] [] [] t59718 = true := by
  dsimp only [t59718, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t97482_ok,t97483_ok,t97484_ok,t97485_ok,t97486_ok]
  decide +kernel
def t59717 : CertTree := (.dual 1 [(1,p 0x2279a294a)] [])
theorem t59717_ok : checkTreeNode 11 72 9 [5,1,8,2,0,0,0,0,4,3] [] [] t59717 = true := by
  decide +kernel
def t59716 : CertTree := (.dual 30 [(1,p 0xaaaaa2394834518828c2),(2,p 0xaaa89e31482c418820c2),(2,p 0xa9e79a29481c318818c2),(1,p 0x79a294a)] [])
theorem t59716_ok : checkTreeNode 11 72 9 [5,1,0,2,0,0,0,0,4,3] [8] [] t59716 = true := by
  decide +kernel
def t30386 : CertTree := (.branch false t59722 [(0,t59723),(2,t59724),(4,t59725),(6,t59726)])
theorem t30386_ok : checkTreeNode 11 72 8 [0,1,0,2,0,5,0,6,4,3] [] [] t30386 = true := by
  dsimp only [t30386, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t59722_ok,t59723_ok,t59724_ok,t59725_ok,t59726_ok]
  decide +kernel
def t30385 : CertTree := (.branch false t59716 [(2,t59717),(4,t59718),(5,t59719),(6,t59720),(7,t59721)])
theorem t30385_ok : checkTreeNode 11 72 8 [5,1,0,2,0,0,0,0,4,3] [] [] t30385 = true := by
  dsimp only [t30385, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t59716_ok,t59717_ok,t59718_ok,t59719_ok,t59720_ok,t59721_ok]
  decide +kernel
def t12574 : CertTree := (.dual 8 [(1,p 0x132c52904883105),(1,p 0xf2c52904883105),(2,p 0x1a58a5205)] [])
theorem t12574_ok : checkTreeNode 11 72 7 [0,1,0,2,0,0,6,5,4,3] [] [] t12574 = true := by
  decide +kernel
def t12573 : CertTree := (.dual 4 [(1,p 0x2639cc3462904883105),(1,p 0x5)] [])
theorem t12573_ok : checkTreeNode 11 72 7 [0,1,0,2,0,6,0,5,4,3] [] [] t12573 = true := by
  decide +kernel
def t12572 : CertTree := (.dual 9999 [(234,p 0x2aa90628731068a310b),(547,p 0x2a88e628631058a3109),(547,p 0x2268c62863105883107),(2500,p 0x78c6305)] [])
theorem t12572_ok : checkTreeNode 11 72 7 [0,1,0,2,6,0,0,5,4,3] [] [] t12572 = true := by
  decide +kernel
def t12571 : CertTree := (.conflictDup 1 3 8 10)
theorem t12571_ok : checkTreeNode 11 72 7 [0,1,6,2,0,0,0,5,4,3] [] [] t12571 = true := by
  decide +kernel
def t12570 : CertTree := (.conflictDup 0 2 8 10)
theorem t12570_ok : checkTreeNode 11 72 7 [6,1,0,2,0,0,0,5,4,3] [] [] t12570 = true := by
  decide +kernel
def t12569 : CertTree := (.dual 30 [(1,p 0x55544729068a310b),(2,p 0x5513c62905883109),(2,p 0x3cf3452903863107),(1,p 0x1e68a5285),(9,p 0x3)] [])
theorem t12569_ok : checkTreeNode 11 72 7 [0,1,0,2,0,0,0,5,4,3] [6] [] t12569 = true := by
  decide +kernel
def t12568 : CertTree := (.dual 8 [(1,p 0x132c52904883105),(1,p 0xf2c52904883105),(2,p 0x1a58a5205)] [])
theorem t12568_ok : checkTreeNode 11 72 7 [0,1,0,2,0,0,5,6,4,3] [] [] t12568 = true := by
  decide +kernel
def t12567 : CertTree := (.dual 10000 [(556,p 0x54a41c520c3c729068c3109),(555,p 0x54a41c520c3c729058a3109),(2778,p 0x5)] [])
theorem t12567_ok : checkTreeNode 11 72 7 [0,1,0,2,0,6,5,0,4,3] [] [] t12567 = true := by
  decide +kernel
def t12566 : CertTree := (.dual 9999 [(667,p 0x54a41c98e628731058a3109),(666,p 0x54a41c88e62873105883109),(4667,p 0x3)] [])
theorem t12566_ok : checkTreeNode 11 72 7 [0,1,0,2,6,0,5,0,4,3] [] [] t12566 = true := by
  decide +kernel
def t12565 : CertTree := (.conflictDup 1 3 8 10)
theorem t12565_ok : checkTreeNode 11 72 7 [0,1,6,2,0,0,5,0,4,3] [] [] t12565 = true := by
  decide +kernel
def t12564 : CertTree := (.conflictDup 0 2 8 10)
theorem t12564_ok : checkTreeNode 11 72 7 [6,1,0,2,0,0,5,0,4,3] [] [] t12564 = true := by
  decide +kernel
def t12563 : CertTree := (.dual 30 [(1,p 0xa94839544729068a310b),(2,p 0xa9483913c62905883109),(2,p 0x14840f3452903863107),(1,p 0x68a5285),(9,p 0x3)] [])
theorem t12563_ok : checkTreeNode 11 72 7 [0,1,0,2,0,0,5,0,4,3] [6] [] t12563 = true := by
  decide +kernel
def t12562 : CertTree := (.advance 8 10 t30386)
theorem t12562_ok : checkTreeNode 11 72 7 [0,1,0,2,0,5,0,6,4,3] [] [] t12562 = true := by
  dsimp only [t12562, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t30386_ok]
  decide +kernel
def t12561 : CertTree := (.dual 10000 [(556,p 0x54a41c520c3c729068c3109),(555,p 0x54a41c520c3c729058a3109),(2778,p 0x5)] [])
theorem t12561_ok : checkTreeNode 11 72 7 [0,1,0,2,0,5,6,0,4,3] [] [] t12561 = true := by
  decide +kernel
def t12560 : CertTree := (.dual 10002 [(370,p 0x55524e610728839068c310d),(618,p 0x55520e60e728739058a310b),(308,p 0x98e7385),(679,p 0x88e7385),(679,p 0x108405),(679,p 0x5)] [])
theorem t12560_ok : checkTreeNode 11 72 7 [0,1,0,2,6,5,0,0,4,3] [] [] t12560 = true := by
  decide +kernel
def t12559 : CertTree := (.conflictDup 1 3 8 10)
theorem t12559_ok : checkTreeNode 11 72 7 [0,1,6,2,0,5,0,0,4,3] [] [] t12559 = true := by
  decide +kernel
def t12558 : CertTree := (.conflictDup 0 2 8 10)
theorem t12558_ok : checkTreeNode 11 72 7 [6,1,0,2,0,5,0,0,4,3] [] [] t12558 = true := by
  decide +kernel
def t12557 : CertTree := (.dual 30 [(1,p 0xaaa51cc44729068a310b),(2,p 0xaaa41cc3c62905883109),(2,p 0xa9e39cc3452903863107),(1,p 0x1ce70a5285),(9,p 0x3)] [])
theorem t12557_ok : checkTreeNode 11 72 7 [0,1,0,2,0,5,0,0,4,3] [6] [] t12557 = true := by
  decide +kernel
def t12556 : CertTree := (.advance 8 10 t30385)
theorem t12556_ok : checkTreeNode 11 72 7 [5,1,0,2,0,0,0,0,4,3] [] [] t12556 = true := by
  dsimp only [t12556, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t30385_ok]
  decide +kernel
def t3946 : CertTree := (.branch false t12569 [(0,t12570),(2,t12571),(4,t12572),(5,t12573),(6,t12574)])
theorem t3946_ok : checkTreeNode 11 72 6 [0,1,0,2,0,0,0,5,4,3] [] [] t3946 = true := by
  dsimp only [t3946, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t12569_ok,t12570_ok,t12571_ok,t12572_ok,t12573_ok,t12574_ok]
  decide +kernel
def t3945 : CertTree := (.branch false t12563 [(0,t12564),(2,t12565),(4,t12566),(5,t12567),(7,t12568)])
theorem t3945_ok : checkTreeNode 11 72 6 [0,1,0,2,0,0,5,0,4,3] [] [] t3945 = true := by
  dsimp only [t3945, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t12563_ok,t12564_ok,t12565_ok,t12566_ok,t12567_ok,t12568_ok]
  decide +kernel
def t3944 : CertTree := (.branch false t12557 [(0,t12558),(2,t12559),(4,t12560),(6,t12561),(7,t12562)])
theorem t3944_ok : checkTreeNode 11 72 6 [0,1,0,2,0,5,0,0,4,3] [] [] t3944 = true := by
  dsimp only [t3944, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t12557_ok,t12558_ok,t12559_ok,t12560_ok,t12561_ok,t12562_ok]
  decide +kernel
def t3943 : CertTree := (.conflictDup 3 5 8 10)
theorem t3943_ok : checkTreeNode 11 72 6 [0,1,0,2,5,0,0,0,4,3] [] [] t3943 = true := by
  decide +kernel
def t3942 : CertTree := (.conflictDup 2 4 8 10)
theorem t3942_ok : checkTreeNode 11 72 6 [0,1,5,2,0,0,0,0,4,3] [] [] t3942 = true := by
  decide +kernel
def t3941 : CertTree := (.advance 0 2 t12556)
theorem t3941_ok : checkTreeNode 11 72 6 [5,1,0,2,0,0,0,0,4,3] [] [] t3941 = true := by
  dsimp only [t3941, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t12556_ok]
  decide +kernel
def t3940 : CertTree := (.dual 30 [(1,p 0x1555544729068a310b),(2,p 0x155513c62905883109),(2,p 0x153cf3452903863107),(1,p 0x1e68a5285),(9,p 0x3)] [])
theorem t3940_ok : checkTreeNode 11 72 6 [0,1,0,2,0,0,0,0,4,3] [5] [] t3940 = true := by
  decide +kernel
def t914 : CertTree := (.dual 30 [(1,p 0xa94a49555520c51e68a310b),(2,p 0xa94a4955511cc51a5883109),(2,p 0xa94a4953cf18c5163863107),(1,p 0xa94a48f18c6084205),(9,p 0x14a503)] [])
theorem t914_ok : checkTreeNode 11 72 5 [0,1,0,0,2,0,0,0,3,0] [4] [] t914 = true := by
  decide +kernel
def t896 : CertTree := (.branch false t3940 [(0,t3941),(2,t3942),(4,t3943),(5,t3944),(6,t3945),(7,t3946)])
theorem t896_ok : checkTreeNode 11 72 5 [0,1,0,2,0,0,0,0,4,3] [] [] t896 = true := by
  dsimp only [t896, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t3940_ok,t3941_ok,t3942_ok,t3943_ok,t3944_ok,t3945_ok,t3946_ok]
  decide +kernel
end Pure11L72
