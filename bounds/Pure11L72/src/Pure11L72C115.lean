import Pure11L72C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000

namespace Pure11L72
open LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge
open LeapsInBounds.Golomb
def t228715 : CertTree := (.conflictDup 3 7 7 10)
theorem t228715_ok : checkTreeNode 11 72 17 [1,8,4,6,16,2,5,15,11,3] [] [] t228715 = true := by
  decide +kernel
def t228714 : CertTree := (.dual 30 [(1,p 0x111ca40c51852882942),(2,p 0x3c62902946),(2,p 0x1a2948),(1,p 0x294a)] [])
theorem t228714_ok : checkTreeNode 11 72 17 [1,8,4,6,0,2,5,15,11,3] [16] [] t228714 = true := by
  decide +kernel
def t228713 : CertTree := (.conflictDup 2 6 7 9)
theorem t228713_ok : checkTreeNode 11 72 17 [1,8,4,6,15,2,5,16,11,3] [] [] t228713 = true := by
  decide +kernel
def t228712 : CertTree := (.dual 30 [(1,p 0xa94838a418420a),(2,p 0x54a41c420c),(2,p 0x5210)] [])
theorem t228712_ok : checkTreeNode 11 72 17 [1,8,4,6,15,2,5,0,11,3] [16] [] t228712 = true := by
  decide +kernel
def t226252 : CertTree := (.branch false t228714 [(4,t228715)])
theorem t226252_ok : checkTreeNode 11 72 16 [1,8,4,6,0,2,5,15,11,3] [] [] t226252 = true := by
  dsimp only [t226252, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t228714_ok,t228715_ok]
  decide +kernel
def t226251 : CertTree := (.branch false t228712 [(7,t228713)])
theorem t226251_ok : checkTreeNode 11 72 16 [1,8,4,6,15,2,5,0,11,3] [] [] t226251 = true := by
  dsimp only [t226251, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t228712_ok,t228713_ok]
  decide +kernel
def t226250 : CertTree := (.dual 1 [(1,p 0x4210)] [])
theorem t226250_ok : checkTreeNode 11 72 16 [1,8,4,6,0,2,5,0,11,3] [15] [] t226250 = true := by
  decide +kernel
def t221299 : CertTree := (.branch false t226250 [(4,t226251),(7,t226252)])
theorem t221299_ok : checkTreeNode 11 72 15 [1,8,4,6,0,2,5,0,11,3] [] [] t221299 = true := by
  dsimp only [t221299, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t226250_ok,t226251_ok,t226252_ok]
  decide +kernel
def t209892 : CertTree := (.conflictDup 1 4 7 10)
theorem t209892_ok : checkTreeNode 11 72 14 [1,11,4,6,0,2,7,13,5,3] [] [] t209892 = true := by
  decide +kernel
def t209891 : CertTree := (.conflictDup 0 4 4 7)
theorem t209891_ok : checkTreeNode 11 72 14 [1,11,4,6,13,2,7,0,5,3] [] [] t209891 = true := by
  decide +kernel
def t209890 : CertTree := (.dual 10 [(1,p 0x54a41c520c3c72903146),(1,p 0x8420314a)] [])
theorem t209890_ok : checkTreeNode 11 72 14 [1,11,4,6,0,2,7,0,5,3] [13] [] t209890 = true := by
  decide +kernel
def t209889 : CertTree := (.conflictDup 1 4 7 10)
theorem t209889_ok : checkTreeNode 11 72 14 [1,10,4,8,0,2,5,13,6,3] [] [] t209889 = true := by
  decide +kernel
def t209888 : CertTree := (.conflictDup 0 3 4 6)
theorem t209888_ok : checkTreeNode 11 72 14 [1,10,4,8,13,2,5,0,6,3] [] [] t209888 = true := by
  decide +kernel
def t209887 : CertTree := (.dual 10 [(1,p 0x54a41c520c3c72903146),(1,p 0x8420314a)] [])
theorem t209887_ok : checkTreeNode 11 72 14 [1,10,4,8,0,2,5,0,6,3] [13] [] t209887 = true := by
  decide +kernel
def t209886 : CertTree := (.advance 8 10 t221299)
theorem t209886_ok : checkTreeNode 11 72 14 [1,8,4,6,0,2,5,0,11,3] [] [] t209886 = true := by
  dsimp only [t209886, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t221299_ok]
  decide +kernel
def t209885 : CertTree := (.conflictDup 1 4 7 9)
theorem t209885_ok : checkTreeNode 11 72 14 [1,11,4,5,0,2,6,13,7,3] [] [] t209885 = true := by
  decide +kernel
def t209884 : CertTree := (.conflictDup 0 4 4 7)
theorem t209884_ok : checkTreeNode 11 72 14 [1,11,4,5,13,2,6,0,7,3] [] [] t209884 = true := by
  decide +kernel
def t209883 : CertTree := (.dual 10 [(1,p 0x54a41c520c3c72903146),(1,p 0x8420314a)] [])
theorem t209883_ok : checkTreeNode 11 72 14 [1,11,4,5,0,2,6,0,7,3] [13] [] t209883 = true := by
  decide +kernel
def t187775 : CertTree := (.conflictDup 3 5 6 8)
theorem t187775_ok : checkTreeNode 11 72 13 [1,0,4,6,12,2,7,11,5,3] [] [] t187775 = true := by
  decide +kernel
def t187774 : CertTree := (.conflictDup 1 3 7 9)
theorem t187774_ok : checkTreeNode 11 72 13 [1,12,4,6,0,2,7,11,5,3] [] [] t187774 = true := by
  decide +kernel
def t187773 : CertTree := (.dual 30 [(1,p 0x22394818a3162882),(2,p 0x1e314814a3122082),(2,p 0xd14a40e1882),(1,p 0x14a50a1082)] [])
theorem t187773_ok : checkTreeNode 11 72 13 [1,0,4,6,0,2,7,11,5,3] [12] [] t187773 = true := by
  decide +kernel
def t187772 : CertTree := (.conflictDup 4 7 7 10)
theorem t187772_ok : checkTreeNode 11 72 13 [1,0,4,6,11,2,7,12,5,3] [] [] t187772 = true := by
  decide +kernel
def t187771 : CertTree := (.conflictDup 0 2 4 6)
theorem t187771_ok : checkTreeNode 11 72 13 [1,12,4,6,11,2,7,0,5,3] [] [] t187771 = true := by
  decide +kernel
def t187770 : CertTree := (.dual 30 [(1,p 0x54a41c520c2105162882),(2,p 0x2a520e2106122082),(2,p 0x29080e1882),(1,p 0xa1082)] [])
theorem t187770_ok : checkTreeNode 11 72 13 [1,0,4,6,11,2,7,0,5,3] [12] [] t187770 = true := by
  decide +kernel
def t187769 : CertTree := (.branch false t209890 [(4,t209891),(7,t209892)])
theorem t187769_ok : checkTreeNode 11 72 13 [1,11,4,6,0,2,7,0,5,3] [] [] t187769 = true := by
  dsimp only [t187769, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t209890_ok,t209891_ok,t209892_ok]
  decide +kernel
def t187768 : CertTree := (.branch false t209887 [(4,t209888),(7,t209889)])
theorem t187768_ok : checkTreeNode 11 72 13 [1,10,4,8,0,2,5,0,6,3] [] [] t187768 = true := by
  dsimp only [t187768, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t209887_ok,t209888_ok,t209889_ok]
  decide +kernel
def t187767 : CertTree := (.advance 0 3 t209886)
theorem t187767_ok : checkTreeNode 11 72 13 [1,8,4,6,0,2,5,0,11,3] [] [] t187767 = true := by
  dsimp only [t187767, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t209886_ok]
  decide +kernel
def t187766 : CertTree := (.conflictDup 3 5 7 9)
theorem t187766_ok : checkTreeNode 11 72 13 [1,0,4,12,5,2,8,11,6,3] [] [] t187766 = true := by
  decide +kernel
def t187765 : CertTree := (.conflictDup 0 3 7 9)
theorem t187765_ok : checkTreeNode 11 72 13 [1,12,4,0,5,2,8,11,6,3] [] [] t187765 = true := by
  decide +kernel
def t187764 : CertTree := (.dual 30 [(1,p 0xf1883162882),(2,p 0xd1483122082),(2,p 0x14840e1882),(1,p 0x10840a1082)] [])
theorem t187764_ok : checkTreeNode 11 72 13 [1,0,4,0,5,2,8,11,6,3] [12] [] t187764 = true := by
  decide +kernel
def t187763 : CertTree := (.conflictDup 2 5 7 10)
theorem t187763_ok : checkTreeNode 11 72 13 [1,0,4,5,12,2,6,11,7,3] [] [] t187763 = true := by
  decide +kernel
def t187762 : CertTree := (.conflictDup 1 4 7 10)
theorem t187762_ok : checkTreeNode 11 72 13 [1,12,4,5,0,2,6,11,7,3] [] [] t187762 = true := by
  decide +kernel
def t187761 : CertTree := (.dual 30 [(1,p 0x22394818a3162882),(2,p 0x1e314814a3122082),(2,p 0xd14a40e1882),(1,p 0x14a50a1082)] [])
theorem t187761_ok : checkTreeNode 11 72 13 [1,0,4,5,0,2,6,11,7,3] [12] [] t187761 = true := by
  decide +kernel
def t187760 : CertTree := (.branch false t209883 [(4,t209884),(7,t209885)])
theorem t187760_ok : checkTreeNode 11 72 13 [1,11,4,5,0,2,6,0,7,3] [] [] t187760 = true := by
  dsimp only [t187760, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t209883_ok,t209884_ok,t209885_ok]
  decide +kernel
def t156882 : CertTree := (.branch false t187773 [(1,t187774),(4,t187775)])
theorem t156882_ok : checkTreeNode 11 72 12 [1,0,4,6,0,2,7,11,5,3] [] [] t156882 = true := by
  dsimp only [t156882, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t187773_ok,t187774_ok,t187775_ok]
  decide +kernel
def t156881 : CertTree := (.branch false t187770 [(1,t187771),(7,t187772)])
theorem t156881_ok : checkTreeNode 11 72 12 [1,0,4,6,11,2,7,0,5,3] [] [] t156881 = true := by
  dsimp only [t156881, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t187770_ok,t187771_ok,t187772_ok]
  decide +kernel
def t156880 : CertTree := (.advance 0 2 t187769)
theorem t156880_ok : checkTreeNode 11 72 12 [1,11,4,6,0,2,7,0,5,3] [] [] t156880 = true := by
  dsimp only [t156880, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t187769_ok]
  decide +kernel
def t156879 : CertTree := (.dual 10000 [(385,p 0x2a520e25061e39481ca3162882),(1153,p 0x2a4a0e21061a314814a3122082)] [])
theorem t156879_ok : checkTreeNode 11 72 12 [1,0,4,6,0,2,7,0,5,3] [11] [] t156879 = true := by
  decide +kernel
def t156878 : CertTree := (.dual 10002 [(417,p 0xd1883122082),(1458,p 0xb14830e1882),(417,p 0x910830e1882)] [])
theorem t156878_ok : checkTreeNode 11 72 12 [1,0,4,0,8,2,5,11,6,3] [] [] t156878 = true := by
  decide +kernel
def t156877 : CertTree := (.conflictDup 2 4 4 7)
theorem t156877_ok : checkTreeNode 11 72 12 [1,0,4,11,8,2,5,0,6,3] [] [] t156877 = true := by
  decide +kernel
def t156876 : CertTree := (.conflictDup 1 3 4 7)
theorem t156876_ok : checkTreeNode 11 72 12 [1,11,4,0,8,2,5,0,6,3] [] [] t156876 = true := by
  decide +kernel
def t156875 : CertTree := (.dual 10000 [(714,p 0x2a520e290614828f1c831a3082),(715,p 0x25080e1882)] [])
theorem t156875_ok : checkTreeNode 11 72 12 [1,0,4,0,8,2,5,0,6,3] [11] [] t156875 = true := by
  decide +kernel
def t156874 : CertTree := (.advance 2 4 t187768)
theorem t156874_ok : checkTreeNode 11 72 12 [1,10,4,8,0,2,5,0,6,3] [] [] t156874 = true := by
  dsimp only [t156874, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t187768_ok]
  decide +kernel
def t156873 : CertTree := (.advance 1 3 t187767)
theorem t156873_ok : checkTreeNode 11 72 12 [1,8,4,6,0,2,5,0,11,3] [] [] t156873 = true := by
  dsimp only [t156873, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t187767_ok]
  decide +kernel
def t156872 : CertTree := (.conflictDup 1 4 5 8)
theorem t156872_ok : checkTreeNode 11 72 12 [1,8,4,6,0,2,5,11,0,3] [] [] t156872 = true := by
  decide +kernel
def t156871 : CertTree := (.conflictDup 1 4 4 7)
theorem t156871_ok : checkTreeNode 11 72 12 [1,8,4,6,11,2,5,0,0,3] [] [] t156871 = true := by
  decide +kernel
def t156870 : CertTree := (.dual 30 [(1,p 0x55529071483111ca40c51852882942),(2,p 0x1554a41c420c3c62902946),(2,p 0x1529081a2948),(1,p 0xa4a4294a)] [])
theorem t156870_ok : checkTreeNode 11 72 12 [1,8,4,6,0,2,5,0,0,3] [11] [] t156870 = true := by
  decide +kernel
def t156869 : CertTree := (.branch false t187764 [(1,t187765),(3,t187766)])
theorem t156869_ok : checkTreeNode 11 72 12 [1,0,4,0,5,2,8,11,6,3] [] [] t156869 = true := by
  dsimp only [t156869, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t187764_ok,t187765_ok,t187766_ok]
  decide +kernel
def t156868 : CertTree := (.conflictDup 2 4 4 7)
theorem t156868_ok : checkTreeNode 11 72 12 [1,0,4,11,5,2,8,0,6,3] [] [] t156868 = true := by
  decide +kernel
def t156867 : CertTree := (.conflictDup 1 3 4 7)
theorem t156867_ok : checkTreeNode 11 72 12 [1,11,4,0,5,2,8,0,6,3] [] [] t156867 = true := by
  decide +kernel
def t156866 : CertTree := (.dual 10000 [(714,p 0x2a520e290614828f1c831a3082),(715,p 0x25080e1882)] [])
theorem t156866_ok : checkTreeNode 11 72 12 [1,0,4,0,5,2,8,0,6,3] [11] [] t156866 = true := by
  decide +kernel
def t156865 : CertTree := (.branch false t187761 [(1,t187762),(4,t187763)])
theorem t156865_ok : checkTreeNode 11 72 12 [1,0,4,5,0,2,6,11,7,3] [] [] t156865 = true := by
  dsimp only [t156865, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t187761_ok,t187762_ok,t187763_ok]
  decide +kernel
def t156864 : CertTree := (.dual 7 [(1,p 0x2a520e2106162082)] [])
theorem t156864_ok : checkTreeNode 11 72 12 [1,0,4,5,11,2,6,0,7,3] [] [] t156864 = true := by
  decide +kernel
def t156863 : CertTree := (.advance 0 2 t187760)
theorem t156863_ok : checkTreeNode 11 72 12 [1,11,4,5,0,2,6,0,7,3] [] [] t156863 = true := by
  dsimp only [t156863, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t187760_ok]
  decide +kernel
def t156862 : CertTree := (.dual 30 [(1,p 0x2a520e290622394818a3162882),(2,p 0x2a520e21061e314814a3122082),(2,p 0x14840d14a40e1882),(1,p 0x14a50a1082)] [])
theorem t156862_ok : checkTreeNode 11 72 12 [1,0,4,5,0,2,6,0,7,3] [11] [] t156862 = true := by
  decide +kernel
def t119782 : CertTree := (.dual 10000 [(714,p 0xd1883122082),(476,p 0xd14830e1882),(953,p 0x910830e1882)] [])
theorem t119782_ok : checkTreeNode 11 72 11 [1,0,4,0,7,2,10,6,5,3] [] [] t119782 = true := by
  decide +kernel
def t119781 : CertTree := (.conflictDup 2 4 7 10)
theorem t119781_ok : checkTreeNode 11 72 11 [1,0,4,10,7,2,0,6,5,3] [] [] t119781 = true := by
  decide +kernel
def t119780 : CertTree := (.conflictDup 1 3 7 10)
theorem t119780_ok : checkTreeNode 11 72 11 [1,10,4,0,7,2,0,6,5,3] [] [] t119780 = true := by
  decide +kernel
def t119779 : CertTree := (.dual 10000 [(714,p 0x1528e610728d1883122082),(476,p 0x78e730d14830e1882),(953,p 0x78e730910830e1882)] [])
theorem t119779_ok : checkTreeNode 11 72 11 [1,0,4,0,7,2,0,6,5,3] [10] [] t119779 = true := by
  decide +kernel
def t119778 : CertTree := (.branch false t156879 [(1,t156880),(4,t156881),(7,t156882)])
theorem t119778_ok : checkTreeNode 11 72 11 [1,0,4,6,0,2,7,0,5,3] [] [] t119778 = true := by
  dsimp only [t119778, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t156879_ok,t156880_ok,t156881_ok,t156882_ok]
  decide +kernel
def t119777 : CertTree := (.branch false t156875 [(1,t156876),(3,t156877),(7,t156878)])
theorem t119777_ok : checkTreeNode 11 72 11 [1,0,4,0,8,2,5,0,6,3] [] [] t119777 = true := by
  dsimp only [t119777, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t156875_ok,t156876_ok,t156877_ok,t156878_ok]
  decide +kernel
def t119776 : CertTree := (.dual 6 [(1,p 0x1e314814a3122082)] [])
theorem t119776_ok : checkTreeNode 11 72 11 [1,0,4,8,0,2,5,10,6,3] [] [] t119776 = true := by
  decide +kernel
def t119775 : CertTree := (.conflictDup 2 4 4 6)
theorem t119775_ok : checkTreeNode 11 72 11 [1,0,4,8,10,2,5,0,6,3] [] [] t119775 = true := by
  decide +kernel
def t119774 : CertTree := (.advance 0 2 t156874)
theorem t119774_ok : checkTreeNode 11 72 11 [1,10,4,8,0,2,5,0,6,3] [] [] t119774 = true := by
  dsimp only [t119774, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t156874_ok]
  decide +kernel
def t119773 : CertTree := (.dual 9999 [(667,p 0x2a520e25061e394814a3162082),(666,p 0x2a520e21061e394814a3122082),(1334,p 0x1084)] [])
theorem t119773_ok : checkTreeNode 11 72 11 [1,0,4,8,0,2,5,0,6,3] [10] [] t119773 = true := by
  decide +kernel
def t119772 : CertTree := (.dual 10003 [(1429,p 0xf18830e1882),(2142,p 0xa1082)] [])
theorem t119772_ok : checkTreeNode 11 72 11 [1,0,4,0,6,2,5,10,9,3] [] [] t119772 = true := by
  decide +kernel
def t119771 : CertTree := (.dual 9998 [(769,p 0xa94838a418520a21041a3082),(1154,p 0xa1082)] [])
theorem t119771_ok : checkTreeNode 11 72 11 [1,0,4,10,6,2,5,0,9,3] [] [] t119771 = true := by
  decide +kernel
def t119770 : CertTree := (.dual 1 [(1,p 0x84202108)] [])
theorem t119770_ok : checkTreeNode 11 72 11 [1,10,4,0,6,2,5,0,9,3] [] [] t119770 = true := by
  decide +kernel
def t119769 : CertTree := (.dual 30 [(1,p 0x2a520e290610828f1883162882),(2,p 0x15290710830d1483122082),(2,p 0x521014840e1882),(1,p 0x10840a1082)] [])
theorem t119769_ok : checkTreeNode 11 72 11 [1,0,4,0,6,2,5,0,9,3] [10] [] t119769 = true := by
  decide +kernel
def t119768 : CertTree := (.branch false t156870 [(4,t156871),(7,t156872),(8,t156873)])
theorem t119768_ok : checkTreeNode 11 72 11 [1,8,4,6,0,2,5,0,0,3] [] [] t119768 = true := by
  dsimp only [t119768, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t156870_ok,t156871_ok,t156872_ok,t156873_ok]
  decide +kernel
def t119767 : CertTree := (.conflictDup 4 7 7 10)
theorem t119767_ok : checkTreeNode 11 72 11 [1,0,4,0,5,2,10,8,6,3] [] [] t119767 = true := by
  decide +kernel
def t119766 : CertTree := (.conflictDup 3 6 7 10)
theorem t119766_ok : checkTreeNode 11 72 11 [1,0,4,10,5,2,0,8,6,3] [] [] t119766 = true := by
  decide +kernel
def t119765 : CertTree := (.conflictDup 1 3 7 9)
theorem t119765_ok : checkTreeNode 11 72 11 [1,10,4,0,5,2,0,8,6,3] [] [] t119765 = true := by
  decide +kernel
def t119764 : CertTree := (.dual 10001 [(1667,p 0x131ce60e728d14830e1882),(833,p 0x1e39cc14840e1882)] [])
theorem t119764_ok : checkTreeNode 11 72 11 [1,0,4,0,5,2,0,8,6,3] [10] [] t119764 = true := by
  decide +kernel
def t119763 : CertTree := (.branch false t156866 [(1,t156867),(3,t156868),(7,t156869)])
theorem t119763_ok : checkTreeNode 11 72 11 [1,0,4,0,5,2,8,0,6,3] [] [] t119763 = true := by
  dsimp only [t119763, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t156866_ok,t156867_ok,t156868_ok,t156869_ok]
  decide +kernel
def t119762 : CertTree := (.conflictDup 0 3 8 10)
theorem t119762_ok : checkTreeNode 11 72 11 [1,8,4,0,5,2,0,6,10,3] [] [] t119762 = true := by
  decide +kernel
def t119761 : CertTree := (.conflictDup 1 3 5 7)
theorem t119761_ok : checkTreeNode 11 72 11 [1,8,4,0,5,2,10,6,0,3] [] [] t119761 = true := by
  decide +kernel
def t119760 : CertTree := (.dual 30 [(1,p 0x54a4a0a94730839439c8),(2,p 0x2a525054839839ca),(2,p 0x1529281e39cc),(1,p 0xa4a439ce)] [])
theorem t119760_ok : checkTreeNode 11 72 11 [1,8,4,10,5,2,0,6,0,3] [] [] t119760 = true := by
  decide +kernel
def t119759 : CertTree := (.dual 10000 [(714,p 0x54a4a0a90730839468c41852082902),(1429,p 0x2a52504473982908)] [])
theorem t119759_ok : checkTreeNode 11 72 11 [1,8,4,0,5,2,0,6,0,3] [10] [] t119759 = true := by
  decide +kernel
def t119758 : CertTree := (.dual 10003 [(1429,p 0xf18830e1882),(2142,p 0xa1082)] [])
theorem t119758_ok : checkTreeNode 11 72 11 [1,0,4,0,5,2,6,10,9,3] [] [] t119758 = true := by
  decide +kernel
def t119757 : CertTree := (.dual 30 [(1,p 0x54a41c520c2105162882),(2,p 0x2a520e2106122082),(2,p 0x29080e1882),(1,p 0xa1082)] [])
theorem t119757_ok : checkTreeNode 11 72 11 [1,0,4,10,5,2,6,0,9,3] [] [] t119757 = true := by
  decide +kernel
def t119756 : CertTree := (.dual 1 [(1,p 0x84202108)] [])
theorem t119756_ok : checkTreeNode 11 72 11 [1,10,4,0,5,2,6,0,9,3] [] [] t119756 = true := by
  decide +kernel
def t119755 : CertTree := (.dual 30 [(1,p 0x2a520e290610828f1883162882),(2,p 0x15290710830d1483122082),(2,p 0x521014840e1882),(1,p 0x10840a1082)] [])
theorem t119755_ok : checkTreeNode 11 72 11 [1,0,4,0,5,2,6,0,9,3] [10] [] t119755 = true := by
  decide +kernel
def t119754 : CertTree := (.branch false t156862 [(1,t156863),(4,t156864),(7,t156865)])
theorem t119754_ok : checkTreeNode 11 72 11 [1,0,4,5,0,2,6,0,7,3] [] [] t119754 = true := by
  dsimp only [t119754, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t156862_ok,t156863_ok,t156864_ok,t156865_ok]
  decide +kernel
def t119753 : CertTree := (.conflictDup 6 8 8 10)
theorem t119753_ok : checkTreeNode 11 72 11 [1,0,4,5,0,2,6,7,10,3] [] [] t119753 = true := by
  decide +kernel
def t119752 : CertTree := (.conflictDup 3 5 5 8)
theorem t119752_ok : checkTreeNode 11 72 11 [1,0,4,5,10,2,6,7,0,3] [] [] t119752 = true := by
  decide +kernel
def t119751 : CertTree := (.conflictDup 0 3 5 8)
theorem t119751_ok : checkTreeNode 11 72 11 [1,10,4,5,0,2,6,7,0,3] [] [] t119751 = true := by
  decide +kernel
def t119750 : CertTree := (.dual 30 [(1,p 0x54a4a0524e292622394818a3162882),(2,p 0x2a525029271e314814a3122082),(2,p 0xa94940d14a40e1882),(1,p 0x525214a50a1082)] [])
theorem t119750_ok : checkTreeNode 11 72 11 [1,0,4,5,0,2,6,7,0,3] [10] [] t119750 = true := by
  decide +kernel
def t81288 : CertTree := (.branch false t119779 [(1,t119780),(3,t119781),(6,t119782)])
theorem t81288_ok : checkTreeNode 11 72 10 [1,0,4,0,7,2,0,6,5,3] [] [] t81288 = true := by
  dsimp only [t81288, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t119779_ok,t119780_ok,t119781_ok,t119782_ok]
  decide +kernel
def t81287 : CertTree := (.dual 10003 [(556,p 0x1e394818a3122082),(1111,p 0x1a314814a3122082)] [])
theorem t81287_ok : checkTreeNode 11 72 10 [1,0,4,6,0,2,9,7,5,3] [] [] t81287 = true := by
  decide +kernel
def t81286 : CertTree := (.conflictDup 3 5 7 10)
theorem t81286_ok : checkTreeNode 11 72 10 [1,0,4,6,9,2,0,7,5,3] [] [] t81286 = true := by
  decide +kernel
def t81285 : CertTree := (.conflictDup 0 2 2 4)
theorem t81285_ok : checkTreeNode 11 72 10 [1,9,4,6,0,2,0,7,5,3] [] [] t81285 = true := by
  decide +kernel
def t81284 : CertTree := (.dual 30 [(1,p 0x1528e622394818a3162882),(2,p 0x1520e61e314814a3122082),(2,p 0x78e730d14a40e1882),(1,p 0x39ce14a50a1082)] [])
theorem t81284_ok : checkTreeNode 11 72 10 [1,0,4,6,0,2,0,7,5,3] [9] [] t81284 = true := by
  decide +kernel
def t81283 : CertTree := (.advance 2 4 t119778)
theorem t81283_ok : checkTreeNode 11 72 10 [1,0,4,6,0,2,7,0,5,3] [] [] t81283 = true := by
  dsimp only [t81283, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t119778_ok]
  decide +kernel
def t81282 : CertTree := (.dual 30 [(1,p 0xf1883162882),(2,p 0xd1483122082),(2,p 0x14840e1882),(1,p 0x10840a1082)] [])
theorem t81282_ok : checkTreeNode 11 72 10 [1,0,4,0,6,2,9,5,7,3] [] [] t81282 = true := by
  decide +kernel
def t81281 : CertTree := (.conflictDup 3 5 7 10)
theorem t81281_ok : checkTreeNode 11 72 10 [1,0,4,9,6,2,0,5,7,3] [] [] t81281 = true := by
  decide +kernel
def t81280 : CertTree := (.conflictDup 0 2 8 10)
theorem t81280_ok : checkTreeNode 11 72 10 [1,9,4,0,6,2,0,5,7,3] [] [] t81280 = true := by
  decide +kernel
def t81279 : CertTree := (.dual 9998 [(833,p 0x1524e610728d1883122082),(834,p 0x78e730b10830e1882),(416,p 0x1e39cc14840e1882)] [])
theorem t81279_ok : checkTreeNode 11 72 10 [1,0,4,0,6,2,0,5,7,3] [9] [] t81279 = true := by
  decide +kernel
def t81278 : CertTree := (.advance 4 6 t119777)
theorem t81278_ok : checkTreeNode 11 72 10 [1,0,4,0,8,2,5,0,6,3] [] [] t81278 = true := by
  dsimp only [t81278, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t119777_ok]
  decide +kernel
def t81277 : CertTree := (.branch false t119773 [(1,t119774),(4,t119775),(7,t119776)])
theorem t81277_ok : checkTreeNode 11 72 10 [1,0,4,8,0,2,5,0,6,3] [] [] t81277 = true := by
  dsimp only [t81277, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t119773_ok,t119774_ok,t119775_ok,t119776_ok]
  decide +kernel
def t81276 : CertTree := (.branch false t119769 [(1,t119770),(3,t119771),(7,t119772)])
theorem t81276_ok : checkTreeNode 11 72 10 [1,0,4,0,6,2,5,0,9,3] [] [] t81276 = true := by
  dsimp only [t81276, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t119769_ok,t119770_ok,t119771_ok,t119772_ok]
  decide +kernel
def t81275 : CertTree := (.dual 10002 [(222,p 0x54a4a0524e29261492911c831a3082),(556,p 0x54a4a0524e292614928f1c83122082),(1111,p 0x525210840e1882)] [])
theorem t81275_ok : checkTreeNode 11 72 10 [1,0,4,0,6,2,5,9,0,3] [] [] t81275 = true := by
  decide +kernel
def t81274 : CertTree := (.conflictDup 2 4 4 7)
theorem t81274_ok : checkTreeNode 11 72 10 [1,0,4,9,6,2,5,0,0,3] [] [] t81274 = true := by
  decide +kernel
def t81273 : CertTree := (.conflictDup 1 3 4 7)
theorem t81273_ok : checkTreeNode 11 72 10 [1,9,4,0,6,2,5,0,0,3] [] [] t81273 = true := by
  decide +kernel
def t81272 : CertTree := (.dual 30 [(1,p 0xaaa520e290610828f1883162882),(2,p 0x555290710830d1483122082),(2,p 0x2a521014840e1882),(1,p 0x525210840a1082)] [])
theorem t81272_ok : checkTreeNode 11 72 10 [1,0,4,0,6,2,5,0,0,3] [9] [] t81272 = true := by
  decide +kernel
def t81271 : CertTree := (.dual 10003 [(556,p 0x1e394818a3122082),(1111,p 0x1a314814a3122082)] [])
theorem t81271_ok : checkTreeNode 11 72 10 [1,0,4,6,0,2,5,9,8,3] [] [] t81271 = true := by
  decide +kernel
def t81270 : CertTree := (.conflictDup 4 6 8 10)
theorem t81270_ok : checkTreeNode 11 72 10 [1,0,4,6,9,2,5,0,8,3] [] [] t81270 = true := by
  decide +kernel
def t81269 : CertTree := (.conflictDup 0 2 2 4)
theorem t81269_ok : checkTreeNode 11 72 10 [1,9,4,6,0,2,5,0,8,3] [] [] t81269 = true := by
  decide +kernel
def t81268 : CertTree := (.dual 30 [(1,p 0x2a520e290622394818a3162882),(2,p 0x2a520e21061e314814a3122082),(2,p 0x14840d14a40e1882),(1,p 0x14a50a1082)] [])
theorem t81268_ok : checkTreeNode 11 72 10 [1,0,4,6,0,2,5,0,8,3] [9] [] t81268 = true := by
  decide +kernel
def t81267 : CertTree := (.dual 10003 [(556,p 0x1e394818a3122082),(1111,p 0x1a314814a3122082)] [])
theorem t81267_ok : checkTreeNode 11 72 10 [1,0,4,6,0,2,5,8,9,3] [] [] t81267 = true := by
  decide +kernel
def t81266 : CertTree := (.conflictDup 3 5 5 8)
theorem t81266_ok : checkTreeNode 11 72 10 [1,0,4,6,9,2,5,8,0,3] [] [] t81266 = true := by
  decide +kernel
def t81265 : CertTree := (.conflictDup 1 3 6 8)
theorem t81265_ok : checkTreeNode 11 72 10 [1,9,4,6,0,2,5,8,0,3] [] [] t81265 = true := by
  decide +kernel
def t81264 : CertTree := (.dual 30 [(1,p 0x54a4a0524e292622394818a3162882),(2,p 0x2a525029271e314814a3122082),(2,p 0xa94940d14a40e1882),(1,p 0x525214a50a1082)] [])
theorem t81264_ok : checkTreeNode 11 72 10 [1,0,4,6,0,2,5,8,0,3] [9] [] t81264 = true := by
  decide +kernel
def t81263 : CertTree := (.advance 2 4 t119768)
theorem t81263_ok : checkTreeNode 11 72 10 [1,8,4,6,0,2,5,0,0,3] [] [] t81263 = true := by
  dsimp only [t81263, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t119768_ok]
  decide +kernel
def t81262 : CertTree := (.branch false t119764 [(1,t119765),(3,t119766),(6,t119767)])
theorem t81262_ok : checkTreeNode 11 72 10 [1,0,4,0,5,2,0,8,6,3] [] [] t81262 = true := by
  dsimp only [t81262, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t119764_ok,t119765_ok,t119766_ok,t119767_ok]
  decide +kernel
def t81261 : CertTree := (.advance 5 7 t119763)
theorem t81261_ok : checkTreeNode 11 72 10 [1,0,4,0,5,2,8,0,6,3] [] [] t81261 = true := by
  dsimp only [t81261, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t119763_ok]
  decide +kernel
def t81260 : CertTree := (.conflictDup 5 7 8 10)
theorem t81260_ok : checkTreeNode 11 72 10 [1,0,4,0,5,2,9,6,8,3] [] [] t81260 = true := by
  decide +kernel
def t81259 : CertTree := (.conflictDup 3 5 7 9)
theorem t81259_ok : checkTreeNode 11 72 10 [1,0,4,9,5,2,0,6,8,3] [] [] t81259 = true := by
  decide +kernel
def t81258 : CertTree := (.conflictDup 0 3 7 9)
theorem t81258_ok : checkTreeNode 11 72 10 [1,9,4,0,5,2,0,6,8,3] [] [] t81258 = true := by
  decide +kernel
def t81257 : CertTree := (.dual 9998 [(833,p 0x1524e610728d1883122082),(834,p 0x78e730b10830e1882),(416,p 0x1e39cc14840e1882)] [])
theorem t81257_ok : checkTreeNode 11 72 10 [1,0,4,0,5,2,0,6,8,3] [9] [] t81257 = true := by
  decide +kernel
def t81256 : CertTree := (.branch false t119759 [(3,t119760),(6,t119761),(8,t119762)])
theorem t81256_ok : checkTreeNode 11 72 10 [1,8,4,0,5,2,0,6,0,3] [] [] t81256 = true := by
  dsimp only [t81256, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t119759_ok,t119760_ok,t119761_ok,t119762_ok]
  decide +kernel
def t81255 : CertTree := (.branch false t119755 [(1,t119756),(3,t119757),(7,t119758)])
theorem t81255_ok : checkTreeNode 11 72 10 [1,0,4,0,5,2,6,0,9,3] [] [] t81255 = true := by
  dsimp only [t81255, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t119755_ok,t119756_ok,t119757_ok,t119758_ok]
  decide +kernel
def t81254 : CertTree := (.dual 10002 [(222,p 0x54a4a0524e29261492911c831a3082),(556,p 0x54a4a0524e292614928f1c83122082),(1111,p 0x525210840e1882)] [])
theorem t81254_ok : checkTreeNode 11 72 10 [1,0,4,0,5,2,6,9,0,3] [] [] t81254 = true := by
  decide +kernel
def t81253 : CertTree := (.conflictDup 2 4 4 7)
theorem t81253_ok : checkTreeNode 11 72 10 [1,0,4,9,5,2,6,0,0,3] [] [] t81253 = true := by
  decide +kernel
def t81252 : CertTree := (.conflictDup 1 3 4 7)
theorem t81252_ok : checkTreeNode 11 72 10 [1,9,4,0,5,2,6,0,0,3] [] [] t81252 = true := by
  decide +kernel
def t81251 : CertTree := (.dual 30 [(1,p 0xaaa520e290610828f1883162882),(2,p 0x555290710830d1483122082),(2,p 0x2a521014840e1882),(1,p 0x525210840a1082)] [])
theorem t81251_ok : checkTreeNode 11 72 10 [1,0,4,0,5,2,6,0,0,3] [9] [] t81251 = true := by
  decide +kernel
def t81250 : CertTree := (.advance 8 10 t119754)
theorem t81250_ok : checkTreeNode 11 72 10 [1,0,4,5,0,2,6,0,7,3] [] [] t81250 = true := by
  dsimp only [t81250, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t119754_ok]
  decide +kernel
def t81249 : CertTree := (.branch false t119750 [(1,t119751),(4,t119752),(8,t119753)])
theorem t81249_ok : checkTreeNode 11 72 10 [1,0,4,5,0,2,6,7,0,3] [] [] t81249 = true := by
  dsimp only [t81249, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t119750_ok,t119751_ok,t119752_ok,t119753_ok]
  decide +kernel
def t47507 : CertTree := (.advance 4 6 t81288)
theorem t47507_ok : checkTreeNode 11 72 9 [1,0,4,0,7,2,0,6,5,3] [] [] t47507 = true := by
  dsimp only [t47507, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t81288_ok]
  decide +kernel
def t47506 : CertTree := (.branch false t81284 [(1,t81285),(4,t81286),(6,t81287)])
theorem t47506_ok : checkTreeNode 11 72 9 [1,0,4,6,0,2,0,7,5,3] [] [] t47506 = true := by
  dsimp only [t47506, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t81284_ok,t81285_ok,t81286_ok,t81287_ok]
  decide +kernel
def t47505 : CertTree := (.advance 5 7 t81283)
theorem t47505_ok : checkTreeNode 11 72 9 [1,0,4,6,0,2,7,0,5,3] [] [] t47505 = true := by
  dsimp only [t47505, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t81283_ok]
  decide +kernel
def t47504 : CertTree := (.branch false t81279 [(1,t81280),(3,t81281),(6,t81282)])
theorem t47504_ok : checkTreeNode 11 72 9 [1,0,4,0,6,2,0,5,7,3] [] [] t47504 = true := by
  dsimp only [t47504, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t81279_ok,t81280_ok,t81281_ok,t81282_ok]
  decide +kernel
def t47503 : CertTree := (.dual 30 [(1,p 0x22394818a3162882),(2,p 0x1e314814a3122082),(2,p 0xd14a40e1882),(1,p 0x14a50a1082)] [])
theorem t47503_ok : checkTreeNode 11 72 9 [1,0,4,6,0,2,7,5,8,3] [] [] t47503 = true := by
  decide +kernel
def t47502 : CertTree := (.conflictDup 3 5 5 8)
theorem t47502_ok : checkTreeNode 11 72 9 [1,0,4,6,8,2,7,5,0,3] [] [] t47502 = true := by
  decide +kernel
def t47501 : CertTree := (.conflictDup 1 3 6 8)
theorem t47501_ok : checkTreeNode 11 72 9 [1,8,4,6,0,2,7,5,0,3] [] [] t47501 = true := by
  decide +kernel
def t47500 : CertTree := (.dual 30 [(1,p 0x54a4a0524e292622394818a3162882),(2,p 0x2a525029271e314814a3122082),(2,p 0xa94940d14a40e1882),(1,p 0x525214a50a1082)] [])
theorem t47500_ok : checkTreeNode 11 72 9 [1,0,4,6,0,2,7,5,0,3] [8] [] t47500 = true := by
  decide +kernel
def t47499 : CertTree := (.conflictDup 0 3 8 10)
theorem t47499_ok : checkTreeNode 11 72 9 [1,6,4,0,0,2,0,5,8,3] [] [] t47499 = true := by
  decide +kernel
def t47498 : CertTree := (.conflictDup 1 3 5 7)
theorem t47498_ok : checkTreeNode 11 72 9 [1,6,4,0,0,2,8,5,0,3] [] [] t47498 = true := by
  decide +kernel
def t47497 : CertTree := (.conflictDup 1 3 4 6)
theorem t47497_ok : checkTreeNode 11 72 9 [1,6,4,0,8,2,0,5,0,3] [] [] t47497 = true := by
  decide +kernel
def t47496 : CertTree := (.dual 4 [(1,p 0xa94941120e61a3148)] [])
theorem t47496_ok : checkTreeNode 11 72 9 [1,6,4,8,0,2,0,5,0,3] [] [] t47496 = true := by
  decide +kernel
def t47495 : CertTree := (.dual 30 [(1,p 0xa94941528e62278c41852082902),(2,p 0xa94941520e61e68a41842082102),(2,p 0xa94940f1ce61a2908),(1,p 0x52521ce7162108)] [])
theorem t47495_ok : checkTreeNode 11 72 9 [1,6,4,0,0,2,0,5,0,3] [8] [] t47495 = true := by
  decide +kernel
def t47494 : CertTree := (.dual 10 [(1,p 0x3cd1883122082),(1,p 0x3c910830e1882)] [])
theorem t47494_ok : checkTreeNode 11 72 9 [1,0,4,0,0,2,5,8,6,3] [] [] t47494 = true := by
  decide +kernel
def t47493 : CertTree := (.advance 8 10 t81278)
theorem t47493_ok : checkTreeNode 11 72 9 [1,0,4,0,8,2,5,0,6,3] [] [] t47493 = true := by
  dsimp only [t47493, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t81278_ok]
  decide +kernel
def t47492 : CertTree := (.advance 8 10 t81277)
theorem t47492_ok : checkTreeNode 11 72 9 [1,0,4,8,0,2,5,0,6,3] [] [] t47492 = true := by
  dsimp only [t47492, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t81277_ok]
  decide +kernel
def t47491 : CertTree := (.conflictDup 0 2 8 10)
theorem t47491_ok : checkTreeNode 11 72 9 [1,8,4,0,0,2,5,0,6,3] [] [] t47491 = true := by
  decide +kernel
def t47490 : CertTree := (.dual 10 [(1,p 0x54a41c4a0c3cd1883122082),(1,p 0x4a103c910830e1882)] [])
theorem t47490_ok : checkTreeNode 11 72 9 [1,0,4,0,0,2,5,0,6,3] [8] [] t47490 = true := by
  decide +kernel
def t47489 : CertTree := (.conflictDup 6 8 8 10)
theorem t47489_ok : checkTreeNode 11 72 9 [1,0,4,0,0,2,5,6,8,3] [] [] t47489 = true := by
  decide +kernel
def t47488 : CertTree := (.dual 4 [(1,p 0xa94940d10830e1882)] [])
theorem t47488_ok : checkTreeNode 11 72 9 [1,0,4,0,8,2,5,6,0,3] [] [] t47488 = true := by
  decide +kernel
def t47487 : CertTree := (.dual 10 [(1,p 0x54a4a0524e292622394818a3122082),(1,p 0x525214a50e1882)] [])
theorem t47487_ok : checkTreeNode 11 72 9 [1,0,4,8,0,2,5,6,0,3] [] [] t47487 = true := by
  decide +kernel
def t47486 : CertTree := (.conflictDup 0 3 5 8)
theorem t47486_ok : checkTreeNode 11 72 9 [1,8,4,0,0,2,5,6,0,3] [] [] t47486 = true := by
  decide +kernel
def t47485 : CertTree := (.dual 30 [(1,p 0xa94940a49c524c44f1883162882),(2,p 0x54a4a0524e3cd1483122082),(2,p 0xa94940d14840e1882),(1,p 0x14948b10840a1082)] [])
theorem t47485_ok : checkTreeNode 11 72 9 [1,0,4,0,0,2,5,6,0,3] [8] [] t47485 = true := by
  decide +kernel
def t47484 : CertTree := (.branch false t81272 [(1,t81273),(3,t81274),(7,t81275),(8,t81276)])
theorem t47484_ok : checkTreeNode 11 72 9 [1,0,4,0,6,2,5,0,0,3] [] [] t47484 = true := by
  dsimp only [t47484, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t81272_ok,t81273_ok,t81274_ok,t81275_ok,t81276_ok]
  decide +kernel
def t47483 : CertTree := (.branch false t81268 [(1,t81269),(4,t81270),(7,t81271)])
theorem t47483_ok : checkTreeNode 11 72 9 [1,0,4,6,0,2,5,0,8,3] [] [] t47483 = true := by
  dsimp only [t47483, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t81268_ok,t81269_ok,t81270_ok,t81271_ok]
  decide +kernel
def t47482 : CertTree := (.branch false t81264 [(1,t81265),(4,t81266),(8,t81267)])
theorem t47482_ok : checkTreeNode 11 72 9 [1,0,4,6,0,2,5,8,0,3] [] [] t47482 = true := by
  dsimp only [t47482, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t81264_ok,t81265_ok,t81266_ok,t81267_ok]
  decide +kernel
def t47481 : CertTree := (.conflictDup 2 4 4 6)
theorem t47481_ok : checkTreeNode 11 72 9 [1,0,4,6,8,2,5,0,0,3] [] [] t47481 = true := by
  decide +kernel
def t47480 : CertTree := (.advance 0 2 t81263)
theorem t47480_ok : checkTreeNode 11 72 9 [1,8,4,6,0,2,5,0,0,3] [] [] t47480 = true := by
  dsimp only [t47480, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t81263_ok]
  decide +kernel
def t47479 : CertTree := (.dual 30 [(1,p 0xaaa520e290622394818a3162882),(2,p 0xaaa520e21061e314814a3122082),(2,p 0xa94840d14a40e1882),(1,p 0x525214a50a1082)] [])
theorem t47479_ok : checkTreeNode 11 72 9 [1,0,4,6,0,2,5,0,0,3] [8] [] t47479 = true := by
  decide +kernel
def t47478 : CertTree := (.advance 8 10 t81262)
theorem t47478_ok : checkTreeNode 11 72 9 [1,0,4,0,5,2,0,8,6,3] [] [] t47478 = true := by
  dsimp only [t47478, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t81262_ok]
  decide +kernel
def t47477 : CertTree := (.advance 8 10 t81261)
theorem t47477_ok : checkTreeNode 11 72 9 [1,0,4,0,5,2,8,0,6,3] [] [] t47477 = true := by
  dsimp only [t47477, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t81261_ok]
  decide +kernel
def t47476 : CertTree := (.dual 4 [(1,p 0xaa239cc1ce50e1882)] [])
theorem t47476_ok : checkTreeNode 11 72 9 [1,0,4,8,5,2,0,0,6,3] [] [] t47476 = true := by
  decide +kernel
def t47475 : CertTree := (.conflictDup 0 2 8 10)
theorem t47475_ok : checkTreeNode 11 72 9 [1,8,4,0,5,2,0,0,6,3] [] [] t47475 = true := by
  decide +kernel
def t47474 : CertTree := (.dual 4 [(1,p 0x5511ce60e728b14830e1882)] [])
theorem t47474_ok : checkTreeNode 11 72 9 [1,0,4,0,5,2,0,0,6,3] [8] [] t47474 = true := by
  decide +kernel
def t47473 : CertTree := (.branch false t81257 [(1,t81258),(3,t81259),(6,t81260)])
theorem t47473_ok : checkTreeNode 11 72 9 [1,0,4,0,5,2,0,6,8,3] [] [] t47473 = true := by
  dsimp only [t47473, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t81257_ok,t81258_ok,t81259_ok,t81260_ok]
  decide +kernel
def t47472 : CertTree := (.dual 4 [(1,p 0xa94940d10830e1882)] [])
theorem t47472_ok : checkTreeNode 11 72 9 [1,0,4,0,5,2,8,6,0,3] [] [] t47472 = true := by
  decide +kernel
def t47471 : CertTree := (.dual 4 [(1,p 0x1529282239cc1ce50e1882)] [])
theorem t47471_ok : checkTreeNode 11 72 9 [1,0,4,8,5,2,0,6,0,3] [] [] t47471 = true := by
  decide +kernel
def t47470 : CertTree := (.advance 0 2 t81256)
theorem t47470_ok : checkTreeNode 11 72 9 [1,8,4,0,5,2,0,6,0,3] [] [] t47470 = true := by
  dsimp only [t47470, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t81256_ok]
  decide +kernel
def t47469 : CertTree := (.dual 10000 [(714,p 0xa94941528e614728f1c831a3082),(715,p 0x1525280e1882)] [])
theorem t47469_ok : checkTreeNode 11 72 9 [1,0,4,0,5,2,0,6,0,3] [8] [] t47469 = true := by
  decide +kernel
def t47468 : CertTree := (.branch false t81251 [(1,t81252),(3,t81253),(7,t81254),(8,t81255)])
theorem t47468_ok : checkTreeNode 11 72 9 [1,0,4,0,5,2,6,0,0,3] [] [] t47468 = true := by
  dsimp only [t47468, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t81251_ok,t81252_ok,t81253_ok,t81254_ok,t81255_ok]
  decide +kernel
def t47467 : CertTree := (.conflictDup 5 7 8 10)
theorem t47467_ok : checkTreeNode 11 72 9 [1,0,4,5,0,2,8,6,7,3] [] [] t47467 = true := by
  decide +kernel
def t47466 : CertTree := (.conflictDup 4 6 8 10)
theorem t47466_ok : checkTreeNode 11 72 9 [1,0,4,5,8,2,0,6,7,3] [] [] t47466 = true := by
  decide +kernel
def t47465 : CertTree := (.conflictDup 0 3 7 9)
theorem t47465_ok : checkTreeNode 11 72 9 [1,8,4,5,0,2,0,6,7,3] [] [] t47465 = true := by
  decide +kernel
def t47464 : CertTree := (.dual 30 [(1,p 0x1528e622394818a3162882),(2,p 0x1520e61e314814a3122082),(2,p 0x78e730d14a40e1882),(1,p 0x39ce14a50a1082)] [])
theorem t47464_ok : checkTreeNode 11 72 9 [1,0,4,5,0,2,0,6,7,3] [8] [] t47464 = true := by
  decide +kernel
def t47463 : CertTree := (.advance 2 4 t81250)
theorem t47463_ok : checkTreeNode 11 72 9 [1,0,4,5,0,2,6,0,7,3] [] [] t47463 = true := by
  dsimp only [t47463, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t81250_ok]
  decide +kernel
def t47462 : CertTree := (.advance 2 4 t81249)
theorem t47462_ok : checkTreeNode 11 72 9 [1,0,4,5,0,2,6,7,0,3] [] [] t47462 = true := by
  dsimp only [t47462, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t81249_ok]
  decide +kernel
def t47461 : CertTree := (.dual 2 [(1,p 0x3c73986922106)] [])
theorem t47461_ok : checkTreeNode 11 72 9 [1,5,4,0,0,2,0,7,8,3] [] [] t47461 = true := by
  decide +kernel
def t47460 : CertTree := (.conflictDup 0 3 5 7)
theorem t47460_ok : checkTreeNode 11 72 9 [1,5,4,0,0,2,8,7,0,3] [] [] t47460 = true := by
  decide +kernel
def t47459 : CertTree := (.conflictDup 0 3 4 6)
theorem t47459_ok : checkTreeNode 11 72 9 [1,5,4,0,8,2,0,7,0,3] [] [] t47459 = true := by
  decide +kernel
def t47458 : CertTree := (.dual 4 [(1,p 0xa94941120e61a3148)] [])
theorem t47458_ok : checkTreeNode 11 72 9 [1,5,4,8,0,2,0,7,0,3] [] [] t47458 = true := by
  decide +kernel
def t47457 : CertTree := (.dual 30 [(1,p 0xa94941528e62278c41852082902),(2,p 0xa94941520e61e68a41842082102),(2,p 0xa94940f1ce61a2908),(1,p 0x52521ce7162108)] [])
theorem t47457_ok : checkTreeNode 11 72 9 [1,5,4,0,0,2,0,7,0,3] [8] [] t47457 = true := by
  decide +kernel
def t23852 : CertTree := (.dual 10002 [(417,p 0x34d1883122082),(1458,p 0x34b14830e1882),(417,p 0x34910830e1882),(833,p 0x294a)] [])
theorem t23852_ok : checkTreeNode 11 72 8 [1,0,4,0,0,2,7,6,5,3] [] [] t23852 = true := by
  decide +kernel
def t23851 : CertTree := (.advance 8 10 t47507)
theorem t23851_ok : checkTreeNode 11 72 8 [1,0,4,0,7,2,0,6,5,3] [] [] t23851 = true := by
  dsimp only [t23851, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t47507_ok]
  decide +kernel
def t23850 : CertTree := (.conflictDup 2 4 7 9)
theorem t23850_ok : checkTreeNode 11 72 8 [1,0,4,7,0,2,0,6,5,3] [] [] t23850 = true := by
  decide +kernel
def t23849 : CertTree := (.conflictDup 0 2 8 10)
theorem t23849_ok : checkTreeNode 11 72 8 [1,7,4,0,0,2,0,6,5,3] [] [] t23849 = true := by
  decide +kernel
def t23848 : CertTree := (.dual 30 [(1,p 0x2a51cc44f1883162882),(2,p 0x2a41cc3cd1483122082),(2,p 0x78e730d14840e1882),(1,p 0xe738b10840a1082)] [])
theorem t23848_ok : checkTreeNode 11 72 8 [1,0,4,0,0,2,0,6,5,3] [7] [] t23848 = true := by
  decide +kernel
def t23847 : CertTree := (.advance 8 10 t47506)
theorem t23847_ok : checkTreeNode 11 72 8 [1,0,4,6,0,2,0,7,5,3] [] [] t23847 = true := by
  dsimp only [t23847, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t47506_ok]
  decide +kernel
def t23846 : CertTree := (.advance 8 10 t47505)
theorem t23846_ok : checkTreeNode 11 72 8 [1,0,4,6,0,2,7,0,5,3] [] [] t23846 = true := by
  dsimp only [t23846, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t47505_ok]
  decide +kernel
def t23845 : CertTree := (.dual 10004 [(385,p 0x2aa94730939441c81ce31a3082),(1538,p 0xa9e39cc1ce50e1882),(769,p 0x4210)] [])
theorem t23845_ok : checkTreeNode 11 72 8 [1,0,4,6,7,2,0,0,5,3] [] [] t23845 = true := by
  decide +kernel
def t23844 : CertTree := (.conflictDup 0 2 8 10)
theorem t23844_ok : checkTreeNode 11 72 8 [1,7,4,6,0,2,0,0,5,3] [] [] t23844 = true := by
  decide +kernel
def t23843 : CertTree := (.dual 30 [(1,p 0x55528e622394818a3162882),(2,p 0x55520e61e314814a3122082),(2,p 0x2a78e730d14a40e1882),(1,p 0x39ce14a50a1082)] [])
theorem t23843_ok : checkTreeNode 11 72 8 [1,0,4,6,0,2,0,0,5,3] [7] [] t23843 = true := by
  decide +kernel
def t23842 : CertTree := (.conflictDup 5 7 8 10)
theorem t23842_ok : checkTreeNode 11 72 8 [1,0,4,0,0,2,7,5,6,3] [] [] t23842 = true := by
  decide +kernel
def t23841 : CertTree := (.conflictDup 4 6 8 10)
theorem t23841_ok : checkTreeNode 11 72 8 [1,0,4,0,7,2,0,5,6,3] [] [] t23841 = true := by
  decide +kernel
def t23840 : CertTree := (.conflictDup 2 4 7 9)
theorem t23840_ok : checkTreeNode 11 72 8 [1,0,4,7,0,2,0,5,6,3] [] [] t23840 = true := by
  decide +kernel
def t23839 : CertTree := (.conflictDup 1 3 7 9)
theorem t23839_ok : checkTreeNode 11 72 8 [1,7,4,0,0,2,0,5,6,3] [] [] t23839 = true := by
  decide +kernel
def t23838 : CertTree := (.dual 30 [(1,p 0x2a51cc44f1883162882),(2,p 0x2a41cc3cd1483122082),(2,p 0x78e730d14840e1882),(1,p 0xe738b10840a1082)] [])
theorem t23838_ok : checkTreeNode 11 72 8 [1,0,4,0,0,2,0,5,6,3] [7] [] t23838 = true := by
  decide +kernel
def t23837 : CertTree := (.dual 30 [(1,p 0x44f1883162882),(2,p 0x3cd1483122082),(2,p 0xd14840e1882),(1,p 0xb10840a1082)] [])
theorem t23837_ok : checkTreeNode 11 72 8 [1,0,4,0,0,2,6,5,7,3] [] [] t23837 = true := by
  decide +kernel
def t23836 : CertTree := (.dual 4 [(1,p 0xa94940b14830e1882)] [])
theorem t23836_ok : checkTreeNode 11 72 8 [1,0,4,0,7,2,6,5,0,3] [] [] t23836 = true := by
  decide +kernel
def t23835 : CertTree := (.conflictDup 2 4 6 8)
theorem t23835_ok : checkTreeNode 11 72 8 [1,0,4,7,0,2,6,5,0,3] [] [] t23835 = true := by
  decide +kernel
def t23834 : CertTree := (.conflictDup 1 3 6 8)
theorem t23834_ok : checkTreeNode 11 72 8 [1,7,4,0,0,2,6,5,0,3] [] [] t23834 = true := by
  decide +kernel
def t23833 : CertTree := (.dual 30 [(1,p 0xa94940a49c524c44f1883162882),(2,p 0x54a4a0524e3cd1483122082),(2,p 0xa94940d14840e1882),(1,p 0x14948b10840a1082)] [])
theorem t23833_ok : checkTreeNode 11 72 8 [1,0,4,0,0,2,6,5,0,3] [7] [] t23833 = true := by
  decide +kernel
def t23832 : CertTree := (.advance 4 6 t47504)
theorem t23832_ok : checkTreeNode 11 72 8 [1,0,4,0,6,2,0,5,7,3] [] [] t23832 = true := by
  dsimp only [t23832, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t47504_ok]
  decide +kernel
def t23831 : CertTree := (.dual 4 [(1,p 0xa94940b14830e1882)] [])
theorem t23831_ok : checkTreeNode 11 72 8 [1,0,4,0,6,2,7,5,0,3] [] [] t23831 = true := by
  decide +kernel
def t23830 : CertTree := (.dual 9998 [(333,p 0x54a4a0a94730939441c820e31a3082),(1667,p 0xa9494111ce60e1882)] [])
theorem t23830_ok : checkTreeNode 11 72 8 [1,0,4,7,6,2,0,5,0,3] [] [] t23830 = true := by
  decide +kernel
def t23829 : CertTree := (.conflictDup 0 2 4 6)
theorem t23829_ok : checkTreeNode 11 72 8 [1,7,4,0,6,2,0,5,0,3] [] [] t23829 = true := by
  decide +kernel
def t23828 : CertTree := (.dual 30 [(1,p 0xa94941528e610728f1883162882),(2,p 0xa94941520e60e728d1483122082),(2,p 0x1529281e39cc14840e1882),(1,p 0xa4a439ce10840a1082)] [])
theorem t23828_ok : checkTreeNode 11 72 8 [1,0,4,0,6,2,0,5,0,3] [7] [] t23828 = true := by
  decide +kernel
def t23827 : CertTree := (.conflictDup 2 4 8 10)
theorem t23827_ok : checkTreeNode 11 72 8 [1,0,4,6,0,2,0,5,7,3] [] [] t23827 = true := by
  decide +kernel
def t23826 : CertTree := (.branch false t47500 [(1,t47501),(4,t47502),(8,t47503)])
theorem t23826_ok : checkTreeNode 11 72 8 [1,0,4,6,0,2,7,5,0,3] [] [] t23826 = true := by
  dsimp only [t23826, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t47500_ok,t47501_ok,t47502_ok,t47503_ok]
  decide +kernel
def t23825 : CertTree := (.dual 9998 [(333,p 0x54a4a0a94730939441c820e31a3082),(1667,p 0xa9494111ce60e1882)] [])
theorem t23825_ok : checkTreeNode 11 72 8 [1,0,4,6,7,2,0,5,0,3] [] [] t23825 = true := by
  decide +kernel
def t23824 : CertTree := (.dual 4 [(1,p 0xa94941120e61a3148)] [])
theorem t23824_ok : checkTreeNode 11 72 8 [1,7,4,6,0,2,0,5,0,3] [] [] t23824 = true := by
  decide +kernel
def t23823 : CertTree := (.dual 30 [(1,p 0xa94941528e622394818a3162882),(2,p 0xa94941520e61e314814a3122082),(2,p 0x54a4a078e730d14a40e1882),(1,p 0xa4a439ce14a50a1082)] [])
theorem t23823_ok : checkTreeNode 11 72 8 [1,0,4,6,0,2,0,5,0,3] [7] [] t23823 = true := by
  decide +kernel
def t23822 : CertTree := (.branch false t47495 [(3,t47496),(4,t47497),(6,t47498),(8,t47499)])
theorem t23822_ok : checkTreeNode 11 72 8 [1,6,4,0,0,2,0,5,0,3] [] [] t23822 = true := by
  dsimp only [t23822, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t47495_ok,t47496_ok,t47497_ok,t47498_ok,t47499_ok]
  decide +kernel
def t23821 : CertTree := (.branch false t47490 [(1,t47491),(3,t47492),(4,t47493),(7,t47494)])
theorem t23821_ok : checkTreeNode 11 72 8 [1,0,4,0,0,2,5,0,6,3] [] [] t23821 = true := by
  dsimp only [t23821, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t47490_ok,t47491_ok,t47492_ok,t47493_ok,t47494_ok]
  decide +kernel
def t23820 : CertTree := (.branch false t47485 [(1,t47486),(3,t47487),(4,t47488),(8,t47489)])
theorem t23820_ok : checkTreeNode 11 72 8 [1,0,4,0,0,2,5,6,0,3] [] [] t23820 = true := by
  dsimp only [t23820, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t47485_ok,t47486_ok,t47487_ok,t47488_ok,t47489_ok]
  decide +kernel
def t23819 : CertTree := (.advance 4 6 t47484)
theorem t23819_ok : checkTreeNode 11 72 8 [1,0,4,0,6,2,5,0,0,3] [] [] t23819 = true := by
  dsimp only [t23819, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t47484_ok]
  decide +kernel
def t23818 : CertTree := (.branch false t47479 [(1,t47480),(4,t47481),(7,t47482),(8,t47483)])
theorem t23818_ok : checkTreeNode 11 72 8 [1,0,4,6,0,2,5,0,0,3] [] [] t23818 = true := by
  dsimp only [t23818, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t47479_ok,t47480_ok,t47481_ok,t47482_ok,t47483_ok]
  decide +kernel
def t23817 : CertTree := (.branch false t47474 [(1,t47475),(3,t47476),(6,t47477),(7,t47478)])
theorem t23817_ok : checkTreeNode 11 72 8 [1,0,4,0,5,2,0,0,6,3] [] [] t23817 = true := by
  dsimp only [t23817, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t47474_ok,t47475_ok,t47476_ok,t47477_ok,t47478_ok]
  decide +kernel
def t23816 : CertTree := (.branch false t47469 [(1,t47470),(3,t47471),(6,t47472),(8,t47473)])
theorem t23816_ok : checkTreeNode 11 72 8 [1,0,4,0,5,2,0,6,0,3] [] [] t23816 = true := by
  dsimp only [t23816, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t47469_ok,t47470_ok,t47471_ok,t47472_ok,t47473_ok]
  decide +kernel
def t23815 : CertTree := (.advance 5 7 t47468)
theorem t23815_ok : checkTreeNode 11 72 8 [1,0,4,0,5,2,6,0,0,3] [] [] t23815 = true := by
  dsimp only [t23815, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t47468_ok]
  decide +kernel
def t23814 : CertTree := (.branch false t47464 [(1,t47465),(4,t47466),(6,t47467)])
theorem t23814_ok : checkTreeNode 11 72 8 [1,0,4,5,0,2,0,6,7,3] [] [] t23814 = true := by
  dsimp only [t23814, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t47464_ok,t47465_ok,t47466_ok,t47467_ok]
  decide +kernel
def t23813 : CertTree := (.conflictDup 2 4 5 7)
theorem t23813_ok : checkTreeNode 11 72 8 [1,0,4,5,0,2,7,6,0,3] [] [] t23813 = true := by
  decide +kernel
def t23812 : CertTree := (.conflictDup 2 4 4 6)
theorem t23812_ok : checkTreeNode 11 72 8 [1,0,4,5,7,2,0,6,0,3] [] [] t23812 = true := by
  decide +kernel
def t23811 : CertTree := (.dual 4 [(1,p 0xa94941120e61a3148)] [])
theorem t23811_ok : checkTreeNode 11 72 8 [1,7,4,5,0,2,0,6,0,3] [] [] t23811 = true := by
  decide +kernel
def t23810 : CertTree := (.dual 30 [(1,p 0xa94941528e622394818a3162882),(2,p 0xa94941520e61e314814a3122082),(2,p 0x54a4a078e730d14a40e1882),(1,p 0xa4a439ce14a50a1082)] [])
theorem t23810_ok : checkTreeNode 11 72 8 [1,0,4,5,0,2,0,6,0,3] [7] [] t23810 = true := by
  decide +kernel
def t23809 : CertTree := (.advance 5 7 t47463)
theorem t23809_ok : checkTreeNode 11 72 8 [1,0,4,5,0,2,6,0,7,3] [] [] t23809 = true := by
  dsimp only [t23809, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t47463_ok]
  decide +kernel
def t23808 : CertTree := (.advance 5 7 t47462)
theorem t23808_ok : checkTreeNode 11 72 8 [1,0,4,5,0,2,6,7,0,3] [] [] t23808 = true := by
  dsimp only [t23808, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t47462_ok]
  decide +kernel
def t23807 : CertTree := (.conflictDup 2 4 4 6)
theorem t23807_ok : checkTreeNode 11 72 8 [1,0,4,5,7,2,6,0,0,3] [] [] t23807 = true := by
  decide +kernel
def t23806 : CertTree := (.conflictDup 0 2 5 7)
theorem t23806_ok : checkTreeNode 11 72 8 [1,7,4,5,0,2,6,0,0,3] [] [] t23806 = true := by
  decide +kernel
def t23805 : CertTree := (.dual 30 [(1,p 0xaaa520e290622394818a3162882),(2,p 0xaaa520e21061e314814a3122082),(2,p 0xa94840d14a40e1882),(1,p 0x525214a50a1082)] [])
theorem t23805_ok : checkTreeNode 11 72 8 [1,0,4,5,0,2,6,0,0,3] [7] [] t23805 = true := by
  decide +kernel
def t23804 : CertTree := (.conflictDup 0 3 8 10)
theorem t23804_ok : checkTreeNode 11 72 8 [1,5,4,0,0,2,0,0,7,3] [] [] t23804 = true := by
  decide +kernel
def t23803 : CertTree := (.branch false t47457 [(3,t47458),(4,t47459),(6,t47460),(8,t47461)])
theorem t23803_ok : checkTreeNode 11 72 8 [1,5,4,0,0,2,0,7,0,3] [] [] t23803 = true := by
  dsimp only [t23803, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t47457_ok,t47458_ok,t47459_ok,t47460_ok,t47461_ok]
  decide +kernel
def t23802 : CertTree := (.conflictDup 1 3 5 7)
theorem t23802_ok : checkTreeNode 11 72 8 [1,5,4,0,0,2,7,0,0,3] [] [] t23802 = true := by
  decide +kernel
def t23801 : CertTree := (.conflictDup 1 3 4 6)
theorem t23801_ok : checkTreeNode 11 72 8 [1,5,4,0,7,2,0,0,0,3] [] [] t23801 = true := by
  decide +kernel
def t23800 : CertTree := (.dual 3 [(1,p 0x154d11ce61a2948)] [])
theorem t23800_ok : checkTreeNode 11 72 8 [1,5,4,7,0,2,0,0,0,3] [] [] t23800 = true := by
  decide +kernel
def t23799 : CertTree := (.dual 16 [(1,p 0x1555324e61e68c41862082102),(1,p 0xaaa890730f24420c2104),(1,p 0xaaa78e730d24420c2104),(1,p 0x5513c7398314a)] [])
theorem t23799_ok : checkTreeNode 11 72 8 [1,5,4,0,0,2,0,0,0,3] [7] [] t23799 = true := by
  decide +kernel
def t9386 : CertTree := (.branch false t23848 [(1,t23849),(3,t23850),(4,t23851),(6,t23852)])
theorem t9386_ok : checkTreeNode 11 72 7 [1,0,4,0,0,2,0,6,5,3] [] [] t9386 = true := by
  dsimp only [t9386, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t23848_ok,t23849_ok,t23850_ok,t23851_ok,t23852_ok]
  decide +kernel
def t9385 : CertTree := (.conflictDup 5 7 8 10)
theorem t9385_ok : checkTreeNode 11 72 7 [1,0,4,0,0,2,6,0,5,3] [] [] t9385 = true := by
  decide +kernel
def t9384 : CertTree := (.conflictDup 4 6 8 10)
theorem t9384_ok : checkTreeNode 11 72 7 [1,0,4,0,6,2,0,0,5,3] [] [] t9384 = true := by
  decide +kernel
def t9383 : CertTree := (.branch false t23843 [(1,t23844),(4,t23845),(6,t23846),(7,t23847)])
theorem t9383_ok : checkTreeNode 11 72 7 [1,0,4,6,0,2,0,0,5,3] [] [] t9383 = true := by
  dsimp only [t9383, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t23843_ok,t23844_ok,t23845_ok,t23846_ok,t23847_ok]
  decide +kernel
def t9382 : CertTree := (.dual 2 [(1,p 0x133c73986922106)] [])
theorem t9382_ok : checkTreeNode 11 72 7 [1,6,4,0,0,2,0,0,5,3] [] [] t9382 = true := by
  decide +kernel
def t9381 : CertTree := (.dual 10002 [(366,p 0xaaa51cc44f1883162882),(610,p 0xaaa41cc3cd1483122082),(244,p 0xa9e39cc34b10830e1882),(365,p 0x2a78e730d14840e1882),(244,p 0x2278e730d10840e1882)] [])
theorem t9381_ok : checkTreeNode 11 72 7 [1,0,4,0,0,2,0,0,5,3] [6] [] t9381 = true := by
  decide +kernel
def t9380 : CertTree := (.branch false t23838 [(1,t23839),(3,t23840),(4,t23841),(6,t23842)])
theorem t9380_ok : checkTreeNode 11 72 7 [1,0,4,0,0,2,0,5,6,3] [] [] t9380 = true := by
  dsimp only [t9380, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t23838_ok,t23839_ok,t23840_ok,t23841_ok,t23842_ok]
  decide +kernel
def t9379 : CertTree := (.branch false t23833 [(1,t23834),(3,t23835),(4,t23836),(8,t23837)])
theorem t9379_ok : checkTreeNode 11 72 7 [1,0,4,0,0,2,6,5,0,3] [] [] t9379 = true := by
  dsimp only [t9379, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t23833_ok,t23834_ok,t23835_ok,t23836_ok,t23837_ok]
  decide +kernel
def t9378 : CertTree := (.branch false t23828 [(1,t23829),(3,t23830),(6,t23831),(8,t23832)])
theorem t9378_ok : checkTreeNode 11 72 7 [1,0,4,0,6,2,0,5,0,3] [] [] t9378 = true := by
  dsimp only [t9378, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t23828_ok,t23829_ok,t23830_ok,t23831_ok,t23832_ok]
  decide +kernel
def t9377 : CertTree := (.branch false t23823 [(1,t23824),(4,t23825),(6,t23826),(8,t23827)])
theorem t9377_ok : checkTreeNode 11 72 7 [1,0,4,6,0,2,0,5,0,3] [] [] t9377 = true := by
  dsimp only [t9377, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t23823_ok,t23824_ok,t23825_ok,t23826_ok,t23827_ok]
  decide +kernel
def t9376 : CertTree := (.advance 0 2 t23822)
theorem t9376_ok : checkTreeNode 11 72 7 [1,6,4,0,0,2,0,5,0,3] [] [] t9376 = true := by
  dsimp only [t9376, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t23822_ok]
  decide +kernel
def t9375 : CertTree := (.dual 30 [(1,p 0x1529282a51cc44f1883162882),(2,p 0x1529282a41cc3cd1483122082),(2,p 0x54a4a078e730d14840e1882),(1,p 0x29290e738b10840a1082)] [])
theorem t9375_ok : checkTreeNode 11 72 7 [1,0,4,0,0,2,0,5,0,3] [6] [] t9375 = true := by
  decide +kernel
def t9374 : CertTree := (.advance 5 7 t23821)
theorem t9374_ok : checkTreeNode 11 72 7 [1,0,4,0,0,2,5,0,6,3] [] [] t9374 = true := by
  dsimp only [t9374, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t23821_ok]
  decide +kernel
def t9373 : CertTree := (.advance 5 7 t23820)
theorem t9373_ok : checkTreeNode 11 72 7 [1,0,4,0,0,2,5,6,0,3] [] [] t9373 = true := by
  dsimp only [t9373, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t23820_ok]
  decide +kernel
def t9372 : CertTree := (.advance 5 7 t23819)
theorem t9372_ok : checkTreeNode 11 72 7 [1,0,4,0,6,2,5,0,0,3] [] [] t9372 = true := by
  dsimp only [t9372, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t23819_ok]
  decide +kernel
def t9371 : CertTree := (.advance 5 7 t23818)
theorem t9371_ok : checkTreeNode 11 72 7 [1,0,4,6,0,2,5,0,0,3] [] [] t9371 = true := by
  dsimp only [t9371, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t23818_ok]
  decide +kernel
def t9370 : CertTree := (.conflictDup 0 2 5 7)
theorem t9370_ok : checkTreeNode 11 72 7 [1,6,4,0,0,2,5,0,0,3] [] [] t9370 = true := by
  decide +kernel
def t9369 : CertTree := (.dual 30 [(1,p 0x1554a41c520c44f1883162882),(2,p 0x1554a41c420c3cd1483122082),(2,p 0xa94840d14840e1882),(1,p 0x14948b10840a1082)] [])
theorem t9369_ok : checkTreeNode 11 72 7 [1,0,4,0,0,2,5,0,0,3] [6] [] t9369 = true := by
  decide +kernel
def t9368 : CertTree := (.advance 4 6 t23817)
theorem t9368_ok : checkTreeNode 11 72 7 [1,0,4,0,5,2,0,0,6,3] [] [] t9368 = true := by
  dsimp only [t9368, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t23817_ok]
  decide +kernel
def t9367 : CertTree := (.advance 4 6 t23816)
theorem t9367_ok : checkTreeNode 11 72 7 [1,0,4,0,5,2,0,6,0,3] [] [] t9367 = true := by
  dsimp only [t9367, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t23816_ok]
  decide +kernel
def t9366 : CertTree := (.advance 4 6 t23815)
theorem t9366_ok : checkTreeNode 11 72 7 [1,0,4,0,5,2,6,0,0,3] [] [] t9366 = true := by
  dsimp only [t9366, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t23815_ok]
  decide +kernel
def t9365 : CertTree := (.dual 10005 [(556,p 0x55554a39851ca1ce41a3082),(555,p 0x2aa9e39cc1ce50e1882),(556,p 0x1554f1ce60e1882)] [])
theorem t9365_ok : checkTreeNode 11 72 7 [1,0,4,6,5,2,0,0,0,3] [] [] t9365 = true := by
  decide +kernel
def t9364 : CertTree := (.conflictDup 0 2 4 6)
theorem t9364_ok : checkTreeNode 11 72 7 [1,6,4,0,5,2,0,0,0,3] [] [] t9364 = true := by
  decide +kernel
def t9363 : CertTree := (.dual 30 [(1,p 0x1555528e610728f1883162882),(2,p 0x1555520e60e728d1483122082),(2,p 0x2aa9e39cc14840e1882),(1,p 0xa4a439ce10840a1082)] [])
theorem t9363_ok : checkTreeNode 11 72 7 [1,0,4,0,5,2,0,0,0,3] [6] [] t9363 = true := by
  decide +kernel
def t9362 : CertTree := (.conflictDup 2 4 8 10)
theorem t9362_ok : checkTreeNode 11 72 7 [1,0,4,5,0,2,0,0,6,3] [] [] t9362 = true := by
  decide +kernel
def t9361 : CertTree := (.branch false t23810 [(1,t23811),(4,t23812),(6,t23813),(8,t23814)])
theorem t9361_ok : checkTreeNode 11 72 7 [1,0,4,5,0,2,0,6,0,3] [] [] t9361 = true := by
  dsimp only [t9361, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t23810_ok,t23811_ok,t23812_ok,t23813_ok,t23814_ok]
  decide +kernel
def t9360 : CertTree := (.branch false t23805 [(1,t23806),(4,t23807),(7,t23808),(8,t23809)])
theorem t9360_ok : checkTreeNode 11 72 7 [1,0,4,5,0,2,6,0,0,3] [] [] t9360 = true := by
  dsimp only [t9360, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t23805_ok,t23806_ok,t23807_ok,t23808_ok,t23809_ok]
  decide +kernel
def t9359 : CertTree := (.dual 10005 [(556,p 0x55554a39851ca1ce41a3082),(555,p 0x2aa9e39cc1ce50e1882),(556,p 0x1554f1ce60e1882)] [])
theorem t9359_ok : checkTreeNode 11 72 7 [1,0,4,5,6,2,0,0,0,3] [] [] t9359 = true := by
  decide +kernel
def t9358 : CertTree := (.dual 10000 [(833,p 0x1555120e61a3148),(834,p 0x154d120e61a3148),(833,p 0x154cf1ce61a2948),(833,p 0x5513c7398294a)] [])
theorem t9358_ok : checkTreeNode 11 72 7 [1,6,4,5,0,2,0,0,0,3] [] [] t9358 = true := by
  decide +kernel
def t9357 : CertTree := (.dual 30 [(1,p 0x1555528e622394818a3162882),(2,p 0x1555520e61e314814a3122082),(2,p 0xaaa78e730d14a40e1882),(1,p 0xa4a439ce14a50a1082)] [])
theorem t9357_ok : checkTreeNode 11 72 7 [1,0,4,5,0,2,0,0,0,3] [6] [] t9357 = true := by
  decide +kernel
def t9356 : CertTree := (.branch false t23799 [(3,t23800),(4,t23801),(6,t23802),(7,t23803),(8,t23804)])
theorem t9356_ok : checkTreeNode 11 72 7 [1,5,4,0,0,2,0,0,0,3] [] [] t9356 = true := by
  dsimp only [t9356, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t23799_ok,t23800_ok,t23801_ok,t23802_ok,t23803_ok,t23804_ok]
  decide +kernel
def t2863 : CertTree := (.branch false t9381 [(1,t9382),(3,t9383),(4,t9384),(6,t9385),(7,t9386)])
theorem t2863_ok : checkTreeNode 11 72 6 [1,0,4,0,0,2,0,0,5,3] [] [] t2863 = true := by
  dsimp only [t2863, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t9381_ok,t9382_ok,t9383_ok,t9384_ok,t9385_ok,t9386_ok]
  decide +kernel
def t2862 : CertTree := (.branch false t9375 [(1,t9376),(3,t9377),(4,t9378),(6,t9379),(8,t9380)])
theorem t2862_ok : checkTreeNode 11 72 6 [1,0,4,0,0,2,0,5,0,3] [] [] t2862 = true := by
  dsimp only [t2862, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t9375_ok,t9376_ok,t9377_ok,t9378_ok,t9379_ok,t9380_ok]
  decide +kernel
def t2861 : CertTree := (.branch false t9369 [(1,t9370),(3,t9371),(4,t9372),(7,t9373),(8,t9374)])
theorem t2861_ok : checkTreeNode 11 72 6 [1,0,4,0,0,2,5,0,0,3] [] [] t2861 = true := by
  dsimp only [t2861, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t9369_ok,t9370_ok,t9371_ok,t9372_ok,t9373_ok,t9374_ok]
  decide +kernel
def t2860 : CertTree := (.branch false t9363 [(1,t9364),(3,t9365),(6,t9366),(7,t9367),(8,t9368)])
theorem t2860_ok : checkTreeNode 11 72 6 [1,0,4,0,5,2,0,0,0,3] [] [] t2860 = true := by
  dsimp only [t2860, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t9363_ok,t9364_ok,t9365_ok,t9366_ok,t9367_ok,t9368_ok]
  decide +kernel
def t2859 : CertTree := (.branch false t9357 [(1,t9358),(4,t9359),(6,t9360),(7,t9361),(8,t9362)])
theorem t2859_ok : checkTreeNode 11 72 6 [1,0,4,5,0,2,0,0,0,3] [] [] t2859 = true := by
  dsimp only [t2859, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t9357_ok,t9358_ok,t9359_ok,t9360_ok,t9361_ok,t9362_ok]
  decide +kernel
def t2858 : CertTree := (.advance 0 2 t9356)
theorem t2858_ok : checkTreeNode 11 72 6 [1,5,4,0,0,2,0,0,0,3] [] [] t2858 = true := by
  dsimp only [t2858, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t9356_ok]
  decide +kernel
def t2857 : CertTree := (.dual 30 [(1,p 0x2aaaa51cc44f1883162882),(2,p 0x2aaaa41cc3cd1483122082),(2,p 0xaaa78e730d14840e1882),(1,p 0x29290e738b10840a1082)] [])
theorem t2857_ok : checkTreeNode 11 72 6 [1,0,4,0,0,2,0,0,0,3] [5] [] t2857 = true := by
  decide +kernel
def t613 : CertTree := (.branch false t2857 [(1,t2858),(3,t2859),(4,t2860),(6,t2861),(7,t2862),(8,t2863)])
theorem t613_ok : checkTreeNode 11 72 5 [1,0,4,0,0,2,0,0,0,3] [] [] t613 = true := by
  dsimp only [t613, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t2857_ok,t2858_ok,t2859_ok,t2860_ok,t2861_ok,t2862_ok,t2863_ok]
  decide +kernel
end Pure11L72
