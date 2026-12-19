import Pure11L72C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000

namespace Pure11L72
open LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge
open LeapsInBounds.Golomb
def t183434 : CertTree := (.conflictDup 3 6 6 9)
theorem t183434_ok : checkTreeNode 11 72 13 [1,2,0,12,7,4,5,10,8,6] [] [] t183434 = true := by
  decide +kernel
def t183433 : CertTree := (.conflictDup 1 3 8 10)
theorem t183433_ok : checkTreeNode 11 72 13 [1,2,12,0,7,4,5,10,8,6] [] [] t183433 = true := by
  decide +kernel
def t183432 : CertTree := (.dual 30 [(1,p 0xf34518828c2),(2,p 0xd2c418820c2),(2,p 0xb1c318818c2),(1,p 0x2108)] [])
theorem t183432_ok : checkTreeNode 11 72 13 [1,2,0,0,7,4,5,10,8,6] [12] [] t183432 = true := by
  decide +kernel
def t183431 : CertTree := (.conflictDup 3 7 7 10)
theorem t183431_ok : checkTreeNode 11 72 13 [1,2,0,10,7,4,5,12,8,6] [] [] t183431 = true := by
  decide +kernel
def t183430 : CertTree := (.conflictDup 1 3 8 10)
theorem t183430_ok : checkTreeNode 11 72 13 [1,2,12,10,7,4,5,0,8,6] [] [] t183430 = true := by
  decide +kernel
def t183429 : CertTree := (.dual 30 [(1,p 0xa94838a418420a34518828c2),(2,p 0x54a41c420c2c418820c2),(2,p 0x52101c318818c2)] [])
theorem t183429_ok : checkTreeNode 11 72 13 [1,2,0,10,7,4,5,0,8,6] [12] [] t183429 = true := by
  decide +kernel
def t183428 : CertTree := (.conflictDup 3 7 7 10)
theorem t183428_ok : checkTreeNode 11 72 13 [1,2,0,10,7,4,5,12,6,8] [] [] t183428 = true := by
  decide +kernel
def t183427 : CertTree := (.conflictDup 1 3 8 10)
theorem t183427_ok : checkTreeNode 11 72 13 [1,2,12,10,7,4,5,0,6,8] [] [] t183427 = true := by
  decide +kernel
def t183426 : CertTree := (.dual 30 [(1,p 0xa94838a418420a34518828c2),(2,p 0x54a41c420c2c418820c2),(2,p 0x52101c318818c2)] [])
theorem t183426_ok : checkTreeNode 11 72 13 [1,2,0,10,7,4,5,0,6,8] [12] [] t183426 = true := by
  decide +kernel
def t150913 : CertTree := (.conflictDup 3 5 7 9)
theorem t150913_ok : checkTreeNode 11 72 12 [1,2,0,10,8,4,5,11,7,6] [] [] t150913 = true := by
  decide +kernel
def t150912 : CertTree := (.conflictDup 1 3 8 10)
theorem t150912_ok : checkTreeNode 11 72 12 [1,2,11,10,8,4,5,0,7,6] [] [] t150912 = true := by
  decide +kernel
def t150911 : CertTree := (.dual 30 [(1,p 0xa94838a418420a34518828c2),(2,p 0x54a41c420c2c418820c2),(2,p 0x52101c318818c2)] [])
theorem t150911_ok : checkTreeNode 11 72 12 [1,2,0,10,8,4,5,0,7,6] [11] [] t150911 = true := by
  decide +kernel
def t150910 : CertTree := (.conflictDup 3 6 7 10)
theorem t150910_ok : checkTreeNode 11 72 12 [1,2,0,8,11,4,5,10,7,6] [] [] t150910 = true := by
  decide +kernel
def t150909 : CertTree := (.conflictDup 1 3 8 10)
theorem t150909_ok : checkTreeNode 11 72 12 [1,2,11,8,0,4,5,10,7,6] [] [] t150909 = true := by
  decide +kernel
def t150908 : CertTree := (.dual 30 [(1,p 0x22394834518828c2),(2,p 0x1e31482c418820c2),(2,p 0x1a29481c318818c2),(1,p 0x294a)] [])
theorem t150908_ok : checkTreeNode 11 72 12 [1,2,0,8,0,4,5,10,7,6] [11] [] t150908 = true := by
  decide +kernel
def t150907 : CertTree := (.conflictDup 3 5 7 9)
theorem t150907_ok : checkTreeNode 11 72 12 [1,2,0,8,10,4,5,11,7,6] [] [] t150907 = true := by
  decide +kernel
def t150906 : CertTree := (.conflictDup 1 3 8 10)
theorem t150906_ok : checkTreeNode 11 72 12 [1,2,11,8,10,4,5,0,7,6] [] [] t150906 = true := by
  decide +kernel
def t150905 : CertTree := (.dual 30 [(1,p 0xa94838a418420a34518828c2),(2,p 0x54a41c420c2c418820c2),(2,p 0x52101c318818c2)] [])
theorem t150905_ok : checkTreeNode 11 72 12 [1,2,0,8,10,4,5,0,7,6] [11] [] t150905 = true := by
  decide +kernel
def t150904 : CertTree := (.conflictDup 3 5 7 9)
theorem t150904_ok : checkTreeNode 11 72 12 [1,2,0,8,10,4,5,7,11,6] [] [] t150904 = true := by
  decide +kernel
def t150903 : CertTree := (.conflictDup 2 4 4 7)
theorem t150903_ok : checkTreeNode 11 72 12 [1,2,11,8,10,4,5,7,0,6] [] [] t150903 = true := by
  decide +kernel
def t150902 : CertTree := (.dual 30 [(1,p 0xa94940a49c524c34518828c2),(2,p 0x54a4a0524e2c418820c2),(2,p 0x2a52501c318818c2),(1,p 0x5252)] [])
theorem t150902_ok : checkTreeNode 11 72 12 [1,2,0,8,10,4,5,7,0,6] [11] [] t150902 = true := by
  decide +kernel
def t150901 : CertTree := (.branch false t183432 [(2,t183433),(3,t183434)])
theorem t150901_ok : checkTreeNode 11 72 12 [1,2,0,0,7,4,5,10,8,6] [] [] t150901 = true := by
  dsimp only [t150901, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t183432_ok,t183433_ok,t183434_ok]
  decide +kernel
def t150900 : CertTree := (.branch false t183429 [(2,t183430),(7,t183431)])
theorem t150900_ok : checkTreeNode 11 72 12 [1,2,0,10,7,4,5,0,8,6] [] [] t150900 = true := by
  dsimp only [t150900, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t183429_ok,t183430_ok,t183431_ok]
  decide +kernel
def t150899 : CertTree := (.conflictDup 3 5 7 9)
theorem t150899_ok : checkTreeNode 11 72 12 [1,2,0,7,11,4,5,10,8,6] [] [] t150899 = true := by
  decide +kernel
def t150898 : CertTree := (.conflictDup 0 3 8 10)
theorem t150898_ok : checkTreeNode 11 72 12 [1,2,11,7,0,4,5,10,8,6] [] [] t150898 = true := by
  decide +kernel
def t150897 : CertTree := (.dual 30 [(1,p 0x22394834518828c2),(2,p 0x1e31482c418820c2),(2,p 0x1a29481c318818c2),(1,p 0x294a)] [])
theorem t150897_ok : checkTreeNode 11 72 12 [1,2,0,7,0,4,5,10,8,6] [11] [] t150897 = true := by
  decide +kernel
def t150896 : CertTree := (.conflictDup 1 4 7 9)
theorem t150896_ok : checkTreeNode 11 72 12 [1,2,10,7,0,4,5,11,8,6] [] [] t150896 = true := by
  decide +kernel
def t150895 : CertTree := (.conflictDup 0 4 4 7)
theorem t150895_ok : checkTreeNode 11 72 12 [1,2,10,7,11,4,5,0,8,6] [] [] t150895 = true := by
  decide +kernel
def t150894 : CertTree := (.dual 30 [(1,p 0x1529071483111ca40c51852882942),(2,p 0x54a41c420c3c62902946),(2,p 0x29081a2948),(1,p 0x294a)] [])
theorem t150894_ok : checkTreeNode 11 72 12 [1,2,10,7,0,4,5,0,8,6] [11] [] t150894 = true := by
  decide +kernel
def t150893 : CertTree := (.conflictDup 3 5 7 9)
theorem t150893_ok : checkTreeNode 11 72 12 [1,2,0,7,11,4,5,8,10,6] [] [] t150893 = true := by
  decide +kernel
def t150892 : CertTree := (.conflictDup 2 4 7 9)
theorem t150892_ok : checkTreeNode 11 72 12 [1,2,11,7,0,4,5,8,10,6] [] [] t150892 = true := by
  decide +kernel
def t150891 : CertTree := (.dual 30 [(1,p 0x22394834518828c2),(2,p 0x1e31482c418820c2),(2,p 0x1a29481c318818c2),(1,p 0x294a)] [])
theorem t150891_ok : checkTreeNode 11 72 12 [1,2,0,7,0,4,5,8,10,6] [11] [] t150891 = true := by
  decide +kernel
def t150890 : CertTree := (.conflictDup 6 8 8 10)
theorem t150890_ok : checkTreeNode 11 72 12 [1,2,0,7,8,4,5,11,10,6] [] [] t150890 = true := by
  decide +kernel
def t150889 : CertTree := (.dual 30 [(1,p 0xa94838a418420a),(2,p 0x54a41c420c),(2,p 0x5210)] [])
theorem t150889_ok : checkTreeNode 11 72 12 [1,2,11,7,8,4,5,0,10,6] [] [] t150889 = true := by
  decide +kernel
def t150888 : CertTree := (.dual 30 [(1,p 0xa94838a418420a34518828c2),(2,p 0x54a41c420c2c418820c2),(2,p 0x52101c318818c2)] [])
theorem t150888_ok : checkTreeNode 11 72 12 [1,2,0,7,8,4,5,0,10,6] [11] [] t150888 = true := by
  decide +kernel
def t150887 : CertTree := (.conflictDup 3 6 7 10)
theorem t150887_ok : checkTreeNode 11 72 12 [1,2,0,11,8,4,5,10,6,7] [] [] t150887 = true := by
  decide +kernel
def t150886 : CertTree := (.conflictDup 1 3 8 10)
theorem t150886_ok : checkTreeNode 11 72 12 [1,2,11,0,8,4,5,10,6,7] [] [] t150886 = true := by
  decide +kernel
def t150885 : CertTree := (.dual 30 [(1,p 0xf34518828c2),(2,p 0xd2c418820c2),(2,p 0xb1c318818c2),(1,p 0x2108)] [])
theorem t150885_ok : checkTreeNode 11 72 12 [1,2,0,0,8,4,5,10,6,7] [11] [] t150885 = true := by
  decide +kernel
def t150884 : CertTree := (.conflictDup 4 7 7 9)
theorem t150884_ok : checkTreeNode 11 72 12 [1,2,0,10,8,4,5,11,6,7] [] [] t150884 = true := by
  decide +kernel
def t150883 : CertTree := (.conflictDup 1 3 8 10)
theorem t150883_ok : checkTreeNode 11 72 12 [1,2,11,10,8,4,5,0,6,7] [] [] t150883 = true := by
  decide +kernel
def t150882 : CertTree := (.dual 30 [(1,p 0xa94838a418420a34518828c2),(2,p 0x54a41c420c2c418820c2),(2,p 0x52101c318818c2)] [])
theorem t150882_ok : checkTreeNode 11 72 12 [1,2,0,10,8,4,5,0,6,7] [11] [] t150882 = true := by
  decide +kernel
def t150881 : CertTree := (.conflictDup 3 6 7 10)
theorem t150881_ok : checkTreeNode 11 72 12 [1,2,0,8,11,4,5,10,6,7] [] [] t150881 = true := by
  decide +kernel
def t150880 : CertTree := (.conflictDup 1 3 8 10)
theorem t150880_ok : checkTreeNode 11 72 12 [1,2,11,8,0,4,5,10,6,7] [] [] t150880 = true := by
  decide +kernel
def t150879 : CertTree := (.dual 30 [(1,p 0x22394834518828c2),(2,p 0x1e31482c418820c2),(2,p 0x1a29481c318818c2),(1,p 0x294a)] [])
theorem t150879_ok : checkTreeNode 11 72 12 [1,2,0,8,0,4,5,10,6,7] [11] [] t150879 = true := by
  decide +kernel
def t150878 : CertTree := (.conflictDup 3 6 6 9)
theorem t150878_ok : checkTreeNode 11 72 12 [1,2,0,8,10,4,5,11,6,7] [] [] t150878 = true := by
  decide +kernel
def t150877 : CertTree := (.conflictDup 1 3 8 10)
theorem t150877_ok : checkTreeNode 11 72 12 [1,2,11,8,10,4,5,0,6,7] [] [] t150877 = true := by
  decide +kernel
def t150876 : CertTree := (.dual 30 [(1,p 0xa94838a418420a34518828c2),(2,p 0x54a41c420c2c418820c2),(2,p 0x52101c318818c2)] [])
theorem t150876_ok : checkTreeNode 11 72 12 [1,2,0,8,10,4,5,0,6,7] [11] [] t150876 = true := by
  decide +kernel
def t150875 : CertTree := (.branch false t183426 [(2,t183427),(7,t183428)])
theorem t150875_ok : checkTreeNode 11 72 12 [1,2,0,10,7,4,5,0,6,8] [] [] t150875 = true := by
  dsimp only [t150875, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t183426_ok,t183427_ok,t183428_ok]
  decide +kernel
def t150874 : CertTree := (.conflictDup 2 4 7 9)
theorem t150874_ok : checkTreeNode 11 72 12 [1,2,10,7,0,4,5,11,6,8] [] [] t150874 = true := by
  decide +kernel
def t150873 : CertTree := (.conflictDup 0 4 4 7)
theorem t150873_ok : checkTreeNode 11 72 12 [1,2,10,7,11,4,5,0,6,8] [] [] t150873 = true := by
  decide +kernel
def t150872 : CertTree := (.dual 30 [(1,p 0x1529071483111ca40c51852882942),(2,p 0x54a41c420c3c62902946),(2,p 0x29081a2948),(1,p 0x294a)] [])
theorem t150872_ok : checkTreeNode 11 72 12 [1,2,10,7,0,4,5,0,6,8] [11] [] t150872 = true := by
  decide +kernel
def t150871 : CertTree := (.conflictDup 4 7 7 9)
theorem t150871_ok : checkTreeNode 11 72 12 [1,2,0,6,10,4,5,11,8,7] [] [] t150871 = true := by
  decide +kernel
def t150870 : CertTree := (.conflictDup 1 4 4 7)
theorem t150870_ok : checkTreeNode 11 72 12 [1,2,11,6,10,4,5,0,8,7] [] [] t150870 = true := by
  decide +kernel
def t150869 : CertTree := (.dual 30 [(1,p 0xa94838a418420a34518828c2),(2,p 0x54a41c420c2c418820c2),(2,p 0x52101c318818c2)] [])
theorem t150869_ok : checkTreeNode 11 72 12 [1,2,0,6,10,4,5,0,8,7] [11] [] t150869 = true := by
  decide +kernel
def t150868 : CertTree := (.conflictDup 0 4 7 9)
theorem t150868_ok : checkTreeNode 11 72 12 [1,2,10,6,0,4,5,11,8,7] [] [] t150868 = true := by
  decide +kernel
def t150867 : CertTree := (.conflictDup 4 6 8 10)
theorem t150867_ok : checkTreeNode 11 72 12 [1,2,10,6,11,4,5,0,8,7] [] [] t150867 = true := by
  decide +kernel
def t150866 : CertTree := (.dual 30 [(1,p 0x1529071483111ca40c51852882942),(2,p 0x54a41c420c3c62902946),(2,p 0x29081a2948),(1,p 0x294a)] [])
theorem t150866_ok : checkTreeNode 11 72 12 [1,2,10,6,0,4,5,0,8,7] [11] [] t150866 = true := by
  decide +kernel
def t150865 : CertTree := (.conflictDup 3 5 6 8)
theorem t150865_ok : checkTreeNode 11 72 12 [1,2,0,6,10,4,5,11,7,8] [] [] t150865 = true := by
  decide +kernel
def t150864 : CertTree := (.conflictDup 1 4 4 7)
theorem t150864_ok : checkTreeNode 11 72 12 [1,2,11,6,10,4,5,0,7,8] [] [] t150864 = true := by
  decide +kernel
def t150863 : CertTree := (.dual 30 [(1,p 0xa94838a418420a34518828c2),(2,p 0x54a41c420c2c418820c2),(2,p 0x52101c318818c2)] [])
theorem t150863_ok : checkTreeNode 11 72 12 [1,2,0,6,10,4,5,0,7,8] [11] [] t150863 = true := by
  decide +kernel
def t112167 : CertTree := (.conflictDup 4 7 7 9)
theorem t112167_ok : checkTreeNode 11 72 11 [1,2,0,0,8,4,5,10,7,6] [] [] t112167 = true := by
  decide +kernel
def t112166 : CertTree := (.branch false t150911 [(2,t150912),(7,t150913)])
theorem t112166_ok : checkTreeNode 11 72 11 [1,2,0,10,8,4,5,0,7,6] [] [] t112166 = true := by
  dsimp only [t112166, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t150911_ok,t150912_ok,t150913_ok]
  decide +kernel
def t112165 : CertTree := (.conflictDup 0 3 8 10)
theorem t112165_ok : checkTreeNode 11 72 11 [1,2,10,0,8,4,5,0,7,6] [] [] t112165 = true := by
  decide +kernel
def t112164 : CertTree := (.dual 30 [(1,p 0x2a520e290610828f34518828c2),(2,p 0x15290710830d2c418820c2),(2,p 0x14840b1c318818c2),(1,p 0x2108)] [])
theorem t112164_ok : checkTreeNode 11 72 11 [1,2,0,0,8,4,5,0,7,6] [10] [] t112164 = true := by
  decide +kernel
def t112163 : CertTree := (.branch false t150908 [(2,t150909),(4,t150910)])
theorem t112163_ok : checkTreeNode 11 72 11 [1,2,0,8,0,4,5,10,7,6] [] [] t112163 = true := by
  dsimp only [t112163, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t150908_ok,t150909_ok,t150910_ok]
  decide +kernel
def t112162 : CertTree := (.branch false t150905 [(2,t150906),(7,t150907)])
theorem t112162_ok : checkTreeNode 11 72 11 [1,2,0,8,10,4,5,0,7,6] [] [] t112162 = true := by
  dsimp only [t112162, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t150905_ok,t150906_ok,t150907_ok]
  decide +kernel
def t112161 : CertTree := (.conflictDup 0 3 8 10)
theorem t112161_ok : checkTreeNode 11 72 11 [1,2,10,8,0,4,5,0,7,6] [] [] t112161 = true := by
  decide +kernel
def t112160 : CertTree := (.dual 7 [(1,p 0x2a520e21061e31482c418820c2)] [])
theorem t112160_ok : checkTreeNode 11 72 11 [1,2,0,8,0,4,5,0,7,6] [10] [] t112160 = true := by
  decide +kernel
def t112159 : CertTree := (.conflictDup 5 8 8 10)
theorem t112159_ok : checkTreeNode 11 72 11 [1,2,0,8,0,4,5,7,10,6] [] [] t112159 = true := by
  decide +kernel
def t112158 : CertTree := (.branch false t150902 [(2,t150903),(8,t150904)])
theorem t112158_ok : checkTreeNode 11 72 11 [1,2,0,8,10,4,5,7,0,6] [] [] t112158 = true := by
  dsimp only [t112158, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t150902_ok,t150903_ok,t150904_ok]
  decide +kernel
def t112157 : CertTree := (.conflictDup 1 3 6 8)
theorem t112157_ok : checkTreeNode 11 72 11 [1,2,10,8,0,4,5,7,0,6] [] [] t112157 = true := by
  decide +kernel
def t112156 : CertTree := (.dual 30 [(1,p 0x54a4a0524e292622394834518828c2),(2,p 0x2a525029271e31482c418820c2),(2,p 0x1529281a29481c318818c2),(1,p 0xa4a4294a)] [])
theorem t112156_ok : checkTreeNode 11 72 11 [1,2,0,8,0,4,5,7,0,6] [10] [] t112156 = true := by
  decide +kernel
def t112155 : CertTree := (.advance 4 6 t150901)
theorem t112155_ok : checkTreeNode 11 72 11 [1,2,0,0,7,4,5,10,8,6] [] [] t112155 = true := by
  dsimp only [t112155, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t150901_ok]
  decide +kernel
def t112154 : CertTree := (.advance 4 6 t150900)
theorem t112154_ok : checkTreeNode 11 72 11 [1,2,0,10,7,4,5,0,8,6] [] [] t112154 = true := by
  dsimp only [t112154, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t150900_ok]
  decide +kernel
def t112153 : CertTree := (.dual 2 [(1,p 0x84202908),(1,p 0x4210)] [])
theorem t112153_ok : checkTreeNode 11 72 11 [1,2,10,0,7,4,5,0,8,6] [] [] t112153 = true := by
  decide +kernel
def t112152 : CertTree := (.dual 30 [(1,p 0x2a520e290610828f34518828c2),(2,p 0x15290710830d2c418820c2),(2,p 0x14840b1c318818c2),(1,p 0x2108)] [])
theorem t112152_ok : checkTreeNode 11 72 11 [1,2,0,0,7,4,5,0,8,6] [10] [] t112152 = true := by
  decide +kernel
def t112151 : CertTree := (.conflictDup 4 7 8 10)
theorem t112151_ok : checkTreeNode 11 72 11 [1,2,0,0,7,4,5,8,10,6] [] [] t112151 = true := by
  decide +kernel
def t112150 : CertTree := (.conflictDup 3 5 5 8)
theorem t112150_ok : checkTreeNode 11 72 11 [1,2,0,10,7,4,5,8,0,6] [] [] t112150 = true := by
  decide +kernel
def t112149 : CertTree := (.conflictDup 0 3 6 8)
theorem t112149_ok : checkTreeNode 11 72 11 [1,2,10,0,7,4,5,8,0,6] [] [] t112149 = true := by
  decide +kernel
def t112148 : CertTree := (.dual 30 [(1,p 0x2a5250292714930f34518828c2),(2,p 0x15292814938d2c418820c2),(2,p 0xa94940b1c318818c2),(1,p 0xa4a42108)] [])
theorem t112148_ok : checkTreeNode 11 72 11 [1,2,0,0,7,4,5,8,0,6] [10] [] t112148 = true := by
  decide +kernel
def t112147 : CertTree := (.conflictDup 4 7 8 10)
theorem t112147_ok : checkTreeNode 11 72 11 [1,2,0,8,7,4,5,0,10,6] [] [] t112147 = true := by
  decide +kernel
def t112146 : CertTree := (.conflictDup 3 5 6 8)
theorem t112146_ok : checkTreeNode 11 72 11 [1,2,0,8,7,4,5,10,0,6] [] [] t112146 = true := by
  decide +kernel
def t112145 : CertTree := (.dual 30 [(1,p 0x2aa94838a418420a),(2,p 0x1554a41c420c),(2,p 0x2a5210),(1,p 0x5252)] [])
theorem t112145_ok : checkTreeNode 11 72 11 [1,2,10,8,7,4,5,0,0,6] [] [] t112145 = true := by
  decide +kernel
def t112144 : CertTree := (.dual 30 [(1,p 0x2aa94838a418420a34518828c2),(2,p 0x1554a41c420c2c418820c2),(2,p 0x2a52101c318818c2),(1,p 0x5252)] [])
theorem t112144_ok : checkTreeNode 11 72 11 [1,2,0,8,7,4,5,0,0,6] [10] [] t112144 = true := by
  decide +kernel
def t112143 : CertTree := (.branch false t150897 [(2,t150898),(4,t150899)])
theorem t112143_ok : checkTreeNode 11 72 11 [1,2,0,7,0,4,5,10,8,6] [] [] t112143 = true := by
  dsimp only [t112143, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t150897_ok,t150898_ok,t150899_ok]
  decide +kernel
def t112142 : CertTree := (.conflictDup 4 6 8 10)
theorem t112142_ok : checkTreeNode 11 72 11 [1,2,0,7,10,4,5,0,8,6] [] [] t112142 = true := by
  decide +kernel
def t112141 : CertTree := (.branch false t150894 [(4,t150895),(7,t150896)])
theorem t112141_ok : checkTreeNode 11 72 11 [1,2,10,7,0,4,5,0,8,6] [] [] t112141 = true := by
  dsimp only [t112141, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t150894_ok,t150895_ok,t150896_ok]
  decide +kernel
def t112140 : CertTree := (.dual 7 [(1,p 0x2a520e21061e31482c418820c2)] [])
theorem t112140_ok : checkTreeNode 11 72 11 [1,2,0,7,0,4,5,0,8,6] [10] [] t112140 = true := by
  decide +kernel
def t112139 : CertTree := (.branch false t150891 [(2,t150892),(4,t150893)])
theorem t112139_ok : checkTreeNode 11 72 11 [1,2,0,7,0,4,5,8,10,6] [] [] t112139 = true := by
  dsimp only [t112139, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t150891_ok,t150892_ok,t150893_ok]
  decide +kernel
def t112138 : CertTree := (.conflictDup 3 5 5 8)
theorem t112138_ok : checkTreeNode 11 72 11 [1,2,0,7,10,4,5,8,0,6] [] [] t112138 = true := by
  decide +kernel
def t112137 : CertTree := (.conflictDup 0 3 6 8)
theorem t112137_ok : checkTreeNode 11 72 11 [1,2,10,7,0,4,5,8,0,6] [] [] t112137 = true := by
  decide +kernel
def t112136 : CertTree := (.dual 30 [(1,p 0x54a4a0524e292622394834518828c2),(2,p 0x2a525029271e31482c418820c2),(2,p 0x1529281a29481c318818c2),(1,p 0xa4a4294a)] [])
theorem t112136_ok : checkTreeNode 11 72 11 [1,2,0,7,0,4,5,8,0,6] [10] [] t112136 = true := by
  decide +kernel
def t112135 : CertTree := (.branch false t150888 [(2,t150889),(7,t150890)])
theorem t112135_ok : checkTreeNode 11 72 11 [1,2,0,7,8,4,5,0,10,6] [] [] t112135 = true := by
  dsimp only [t112135, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t150888_ok,t150889_ok,t150890_ok]
  decide +kernel
def t112134 : CertTree := (.conflictDup 3 5 6 8)
theorem t112134_ok : checkTreeNode 11 72 11 [1,2,0,7,8,4,5,10,0,6] [] [] t112134 = true := by
  decide +kernel
def t112133 : CertTree := (.conflictDup 2 4 4 7)
theorem t112133_ok : checkTreeNode 11 72 11 [1,2,10,7,8,4,5,0,0,6] [] [] t112133 = true := by
  decide +kernel
def t112132 : CertTree := (.dual 30 [(1,p 0x2aa94838a418420a34518828c2),(2,p 0x1554a41c420c2c418820c2),(2,p 0x2a52101c318818c2),(1,p 0x5252)] [])
theorem t112132_ok : checkTreeNode 11 72 11 [1,2,0,7,8,4,5,0,0,6] [10] [] t112132 = true := by
  decide +kernel
def t112131 : CertTree := (.branch false t150885 [(2,t150886),(3,t150887)])
theorem t112131_ok : checkTreeNode 11 72 11 [1,2,0,0,8,4,5,10,6,7] [] [] t112131 = true := by
  dsimp only [t112131, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t150885_ok,t150886_ok,t150887_ok]
  decide +kernel
def t112130 : CertTree := (.branch false t150882 [(2,t150883),(7,t150884)])
theorem t112130_ok : checkTreeNode 11 72 11 [1,2,0,10,8,4,5,0,6,7] [] [] t112130 = true := by
  dsimp only [t112130, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t150882_ok,t150883_ok,t150884_ok]
  decide +kernel
def t112129 : CertTree := (.conflictDup 0 3 8 10)
theorem t112129_ok : checkTreeNode 11 72 11 [1,2,10,0,8,4,5,0,6,7] [] [] t112129 = true := by
  decide +kernel
def t112128 : CertTree := (.dual 30 [(1,p 0x2a520e290610828f34518828c2),(2,p 0x15290710830d2c418820c2),(2,p 0x14840b1c318818c2),(1,p 0x2108)] [])
theorem t112128_ok : checkTreeNode 11 72 11 [1,2,0,0,8,4,5,0,6,7] [10] [] t112128 = true := by
  decide +kernel
def t112127 : CertTree := (.branch false t150879 [(2,t150880),(4,t150881)])
theorem t112127_ok : checkTreeNode 11 72 11 [1,2,0,8,0,4,5,10,6,7] [] [] t112127 = true := by
  dsimp only [t112127, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t150879_ok,t150880_ok,t150881_ok]
  decide +kernel
def t112126 : CertTree := (.branch false t150876 [(2,t150877),(7,t150878)])
theorem t112126_ok : checkTreeNode 11 72 11 [1,2,0,8,10,4,5,0,6,7] [] [] t112126 = true := by
  dsimp only [t112126, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t150876_ok,t150877_ok,t150878_ok]
  decide +kernel
def t112125 : CertTree := (.conflictDup 0 3 8 10)
theorem t112125_ok : checkTreeNode 11 72 11 [1,2,10,8,0,4,5,0,6,7] [] [] t112125 = true := by
  decide +kernel
def t112124 : CertTree := (.dual 30 [(1,p 0x2a520e290622394834518828c2),(2,p 0x2a520e21061e31482c418820c2),(2,p 0x29081a29481c318818c2),(1,p 0x294a)] [])
theorem t112124_ok : checkTreeNode 11 72 11 [1,2,0,8,0,4,5,0,6,7] [10] [] t112124 = true := by
  decide +kernel
def t112123 : CertTree := (.conflictDup 4 7 7 9)
theorem t112123_ok : checkTreeNode 11 72 11 [1,2,0,0,7,4,5,10,6,8] [] [] t112123 = true := by
  decide +kernel
def t112122 : CertTree := (.advance 4 6 t150875)
theorem t112122_ok : checkTreeNode 11 72 11 [1,2,0,10,7,4,5,0,6,8] [] [] t112122 = true := by
  dsimp only [t112122, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t150875_ok]
  decide +kernel
def t112121 : CertTree := (.dual 2 [(1,p 0x84202908),(1,p 0x4210)] [])
theorem t112121_ok : checkTreeNode 11 72 11 [1,2,10,0,7,4,5,0,6,8] [] [] t112121 = true := by
  decide +kernel
def t112120 : CertTree := (.dual 30 [(1,p 0x2a520e290610828f34518828c2),(2,p 0x15290710830d2c418820c2),(2,p 0x14840b1c318818c2),(1,p 0x2108)] [])
theorem t112120_ok : checkTreeNode 11 72 11 [1,2,0,0,7,4,5,0,6,8] [10] [] t112120 = true := by
  decide +kernel
def t112119 : CertTree := (.dual 6 [(1,p 0x1e394824418820c2)] [])
theorem t112119_ok : checkTreeNode 11 72 11 [1,2,0,7,0,4,5,10,6,8] [] [] t112119 = true := by
  decide +kernel
def t112118 : CertTree := (.conflictDup 4 6 8 10)
theorem t112118_ok : checkTreeNode 11 72 11 [1,2,0,7,10,4,5,0,6,8] [] [] t112118 = true := by
  decide +kernel
def t112117 : CertTree := (.branch false t150872 [(4,t150873),(7,t150874)])
theorem t112117_ok : checkTreeNode 11 72 11 [1,2,10,7,0,4,5,0,6,8] [] [] t112117 = true := by
  dsimp only [t112117, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t150872_ok,t150873_ok,t150874_ok]
  decide +kernel
def t112116 : CertTree := (.dual 30 [(1,p 0x2a520e290622394834518828c2),(2,p 0x2a520e21061e31482c418820c2),(2,p 0x29081a29481c318818c2),(1,p 0x294a)] [])
theorem t112116_ok : checkTreeNode 11 72 11 [1,2,0,7,0,4,5,0,6,8] [10] [] t112116 = true := by
  decide +kernel
def t112115 : CertTree := (.conflictDup 6 8 8 10)
theorem t112115_ok : checkTreeNode 11 72 11 [1,2,0,6,0,4,5,10,8,7] [] [] t112115 = true := by
  decide +kernel
def t112114 : CertTree := (.branch false t150869 [(2,t150870),(7,t150871)])
theorem t112114_ok : checkTreeNode 11 72 11 [1,2,0,6,10,4,5,0,8,7] [] [] t112114 = true := by
  dsimp only [t112114, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t150869_ok,t150870_ok,t150871_ok]
  decide +kernel
def t112113 : CertTree := (.branch false t150866 [(4,t150867),(7,t150868)])
theorem t112113_ok : checkTreeNode 11 72 11 [1,2,10,6,0,4,5,0,8,7] [] [] t112113 = true := by
  dsimp only [t112113, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t150866_ok,t150867_ok,t150868_ok]
  decide +kernel
def t112112 : CertTree := (.dual 30 [(1,p 0x2a520e290622394834518828c2),(2,p 0x2a520e21061e31482c418820c2),(2,p 0x29081a29481c318818c2),(1,p 0x294a)] [])
theorem t112112_ok : checkTreeNode 11 72 11 [1,2,0,6,0,4,5,0,8,7] [10] [] t112112 = true := by
  decide +kernel
def t112111 : CertTree := (.conflictDup 5 8 8 10)
theorem t112111_ok : checkTreeNode 11 72 11 [1,2,0,6,0,4,5,8,10,7] [] [] t112111 = true := by
  decide +kernel
def t112110 : CertTree := (.dual 10 [(1,p 0xa94940a49c524c34518828c2)] [])
theorem t112110_ok : checkTreeNode 11 72 11 [1,2,0,6,10,4,5,8,0,7] [] [] t112110 = true := by
  decide +kernel
def t112109 : CertTree := (.conflictDup 0 3 6 8)
theorem t112109_ok : checkTreeNode 11 72 11 [1,2,10,6,0,4,5,8,0,7] [] [] t112109 = true := by
  decide +kernel
def t112108 : CertTree := (.dual 30 [(1,p 0x54a4a0524e292622394834518828c2),(2,p 0x2a525029271e31482c418820c2),(2,p 0x1529281a29481c318818c2),(1,p 0xa4a4294a)] [])
theorem t112108_ok : checkTreeNode 11 72 11 [1,2,0,6,0,4,5,8,0,7] [10] [] t112108 = true := by
  decide +kernel
def t112107 : CertTree := (.conflictDup 6 8 8 10)
theorem t112107_ok : checkTreeNode 11 72 11 [1,2,0,6,0,4,5,10,7,8] [] [] t112107 = true := by
  decide +kernel
def t112106 : CertTree := (.branch false t150863 [(2,t150864),(7,t150865)])
theorem t112106_ok : checkTreeNode 11 72 11 [1,2,0,6,10,4,5,0,7,8] [] [] t112106 = true := by
  dsimp only [t112106, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t150863_ok,t150864_ok,t150865_ok]
  decide +kernel
def t112105 : CertTree := (.dual 5 [(1,p 0x264a0e21061e3148)] [])
theorem t112105_ok : checkTreeNode 11 72 11 [1,2,10,6,0,4,5,0,7,8] [] [] t112105 = true := by
  decide +kernel
def t112104 : CertTree := (.dual 30 [(1,p 0x2a520e290622394834518828c2),(2,p 0x2a520e21061e31482c418820c2),(2,p 0x29081a29481c318818c2),(1,p 0x294a)] [])
theorem t112104_ok : checkTreeNode 11 72 11 [1,2,0,6,0,4,5,0,7,8] [10] [] t112104 = true := by
  decide +kernel
def t72648 : CertTree := (.branch false t112164 [(2,t112165),(3,t112166),(7,t112167)])
theorem t72648_ok : checkTreeNode 11 72 10 [1,2,0,0,8,4,5,0,7,6] [] [] t72648 = true := by
  dsimp only [t72648, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t112164_ok,t112165_ok,t112166_ok,t112167_ok]
  decide +kernel
def t72647 : CertTree := (.branch false t112160 [(2,t112161),(4,t112162),(7,t112163)])
theorem t72647_ok : checkTreeNode 11 72 10 [1,2,0,8,0,4,5,0,7,6] [] [] t72647 = true := by
  dsimp only [t72647, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t112160_ok,t112161_ok,t112162_ok,t112163_ok]
  decide +kernel
def t72646 : CertTree := (.branch false t112156 [(2,t112157),(4,t112158),(8,t112159)])
theorem t72646_ok : checkTreeNode 11 72 10 [1,2,0,8,0,4,5,7,0,6] [] [] t72646 = true := by
  dsimp only [t72646, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t112156_ok,t112157_ok,t112158_ok,t112159_ok]
  decide +kernel
def t72645 : CertTree := (.branch false t112152 [(2,t112153),(3,t112154),(7,t112155)])
theorem t72645_ok : checkTreeNode 11 72 10 [1,2,0,0,7,4,5,0,8,6] [] [] t72645 = true := by
  dsimp only [t72645, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t112152_ok,t112153_ok,t112154_ok,t112155_ok]
  decide +kernel
def t72644 : CertTree := (.branch false t112148 [(2,t112149),(3,t112150),(8,t112151)])
theorem t72644_ok : checkTreeNode 11 72 10 [1,2,0,0,7,4,5,8,0,6] [] [] t72644 = true := by
  dsimp only [t72644, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t112148_ok,t112149_ok,t112150_ok,t112151_ok]
  decide +kernel
def t72643 : CertTree := (.branch false t112144 [(2,t112145),(7,t112146),(8,t112147)])
theorem t72643_ok : checkTreeNode 11 72 10 [1,2,0,8,7,4,5,0,0,6] [] [] t72643 = true := by
  dsimp only [t72643, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t112144_ok,t112145_ok,t112146_ok,t112147_ok]
  decide +kernel
def t72642 : CertTree := (.branch false t112140 [(2,t112141),(4,t112142),(7,t112143)])
theorem t72642_ok : checkTreeNode 11 72 10 [1,2,0,7,0,4,5,0,8,6] [] [] t72642 = true := by
  dsimp only [t72642, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t112140_ok,t112141_ok,t112142_ok,t112143_ok]
  decide +kernel
def t72641 : CertTree := (.branch false t112136 [(2,t112137),(4,t112138),(8,t112139)])
theorem t72641_ok : checkTreeNode 11 72 10 [1,2,0,7,0,4,5,8,0,6] [] [] t72641 = true := by
  dsimp only [t72641, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t112136_ok,t112137_ok,t112138_ok,t112139_ok]
  decide +kernel
def t72640 : CertTree := (.branch false t112132 [(2,t112133),(7,t112134),(8,t112135)])
theorem t72640_ok : checkTreeNode 11 72 10 [1,2,0,7,8,4,5,0,0,6] [] [] t72640 = true := by
  dsimp only [t72640, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t112132_ok,t112133_ok,t112134_ok,t112135_ok]
  decide +kernel
def t72639 : CertTree := (.branch false t112128 [(2,t112129),(3,t112130),(7,t112131)])
theorem t72639_ok : checkTreeNode 11 72 10 [1,2,0,0,8,4,5,0,6,7] [] [] t72639 = true := by
  dsimp only [t72639, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t112128_ok,t112129_ok,t112130_ok,t112131_ok]
  decide +kernel
def t72638 : CertTree := (.branch false t112124 [(2,t112125),(4,t112126),(7,t112127)])
theorem t72638_ok : checkTreeNode 11 72 10 [1,2,0,8,0,4,5,0,6,7] [] [] t72638 = true := by
  dsimp only [t72638, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t112124_ok,t112125_ok,t112126_ok,t112127_ok]
  decide +kernel
def t72637 : CertTree := (.branch false t112120 [(2,t112121),(3,t112122),(7,t112123)])
theorem t72637_ok : checkTreeNode 11 72 10 [1,2,0,0,7,4,5,0,6,8] [] [] t72637 = true := by
  dsimp only [t72637, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t112120_ok,t112121_ok,t112122_ok,t112123_ok]
  decide +kernel
def t72636 : CertTree := (.branch false t112116 [(2,t112117),(4,t112118),(7,t112119)])
theorem t72636_ok : checkTreeNode 11 72 10 [1,2,0,7,0,4,5,0,6,8] [] [] t72636 = true := by
  dsimp only [t72636, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t112116_ok,t112117_ok,t112118_ok,t112119_ok]
  decide +kernel
def t72635 : CertTree := (.branch false t112112 [(2,t112113),(4,t112114),(7,t112115)])
theorem t72635_ok : checkTreeNode 11 72 10 [1,2,0,6,0,4,5,0,8,7] [] [] t72635 = true := by
  dsimp only [t72635, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t112112_ok,t112113_ok,t112114_ok,t112115_ok]
  decide +kernel
def t72634 : CertTree := (.branch false t112108 [(2,t112109),(4,t112110),(8,t112111)])
theorem t72634_ok : checkTreeNode 11 72 10 [1,2,0,6,0,4,5,8,0,7] [] [] t72634 = true := by
  dsimp only [t72634, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t112108_ok,t112109_ok,t112110_ok,t112111_ok]
  decide +kernel
def t72633 : CertTree := (.branch false t112104 [(2,t112105),(4,t112106),(7,t112107)])
theorem t72633_ok : checkTreeNode 11 72 10 [1,2,0,6,0,4,5,0,7,8] [] [] t72633 = true := by
  dsimp only [t72633, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t112104_ok,t112105_ok,t112106_ok,t112107_ok]
  decide +kernel
def t40410 : CertTree := (.conflictDup 6 8 8 10)
theorem t40410_ok : checkTreeNode 11 72 9 [1,2,0,0,0,4,5,8,7,6] [] [] t40410 = true := by
  decide +kernel
def t40409 : CertTree := (.advance 5 7 t72648)
theorem t40409_ok : checkTreeNode 11 72 9 [1,2,0,0,8,4,5,0,7,6] [] [] t40409 = true := by
  dsimp only [t40409, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t72648_ok]
  decide +kernel
def t40408 : CertTree := (.advance 5 7 t72647)
theorem t40408_ok : checkTreeNode 11 72 9 [1,2,0,8,0,4,5,0,7,6] [] [] t40408 = true := by
  dsimp only [t40408, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t72647_ok]
  decide +kernel
def t40407 : CertTree := (.dual 4 [(1,p 0x1321071a2108),(1,p 0x2108162108),(1,p 0x162108),(1,p 0x2108)] [])
theorem t40407_ok : checkTreeNode 11 72 9 [1,2,8,0,0,4,5,0,7,6] [] [] t40407 = true := by
  decide +kernel
def t40406 : CertTree := (.dual 30 [(1,p 0x54a41c520c44f34518828c2),(2,p 0x54a41c420c3cd2c418820c2),(2,p 0x521034b1c318818c2),(1,p 0x162108)] [])
theorem t40406_ok : checkTreeNode 11 72 9 [1,2,0,0,0,4,5,0,7,6] [8] [] t40406 = true := by
  decide +kernel
def t40405 : CertTree := (.dual 6 [(1,p 0x44d24418820c2)] [])
theorem t40405_ok : checkTreeNode 11 72 9 [1,2,0,0,0,4,5,7,8,6] [] [] t40405 = true := by
  decide +kernel
def t40404 : CertTree := (.conflictDup 4 6 6 8)
theorem t40404_ok : checkTreeNode 11 72 9 [1,2,0,0,8,4,5,7,0,6] [] [] t40404 = true := by
  decide +kernel
def t40403 : CertTree := (.advance 5 7 t72646)
theorem t40403_ok : checkTreeNode 11 72 9 [1,2,0,8,0,4,5,7,0,6] [] [] t40403 = true := by
  dsimp only [t40403, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t72646_ok]
  decide +kernel
def t40402 : CertTree := (.dual 2 [(1,p 0x2929162108),(1,p 0x162108)] [])
theorem t40402_ok : checkTreeNode 11 72 9 [1,2,8,0,0,4,5,7,0,6] [] [] t40402 = true := by
  decide +kernel
def t40401 : CertTree := (.dual 30 [(1,p 0xa94940a49c524c44f34518828c2),(2,p 0x54a4a0524e3cd2c418820c2),(2,p 0x2a525034b1c318818c2),(1,p 0x2929162108)] [])
theorem t40401_ok : checkTreeNode 11 72 9 [1,2,0,0,0,4,5,7,0,6] [8] [] t40401 = true := by
  decide +kernel
def t40400 : CertTree := (.advance 5 7 t72645)
theorem t40400_ok : checkTreeNode 11 72 9 [1,2,0,0,7,4,5,0,8,6] [] [] t40400 = true := by
  dsimp only [t40400, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t72645_ok]
  decide +kernel
def t40399 : CertTree := (.advance 5 7 t72644)
theorem t40399_ok : checkTreeNode 11 72 9 [1,2,0,0,7,4,5,8,0,6] [] [] t40399 = true := by
  dsimp only [t40399, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t72644_ok]
  decide +kernel
def t40398 : CertTree := (.advance 5 7 t72643)
theorem t40398_ok : checkTreeNode 11 72 9 [1,2,0,8,7,4,5,0,0,6] [] [] t40398 = true := by
  dsimp only [t40398, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t72643_ok]
  decide +kernel
def t40397 : CertTree := (.conflictDup 0 3 4 6)
theorem t40397_ok : checkTreeNode 11 72 9 [1,2,8,0,7,4,5,0,0,6] [] [] t40397 = true := by
  decide +kernel
def t40396 : CertTree := (.dual 30 [(1,p 0xaaa520e290610828f34518828c2),(2,p 0x555290710830d2c418820c2),(2,p 0xa94840b1c318818c2),(1,p 0xa4a42108)] [])
theorem t40396_ok : checkTreeNode 11 72 9 [1,2,0,0,7,4,5,0,0,6] [8] [] t40396 = true := by
  decide +kernel
def t40395 : CertTree := (.advance 5 7 t72642)
theorem t40395_ok : checkTreeNode 11 72 9 [1,2,0,7,0,4,5,0,8,6] [] [] t40395 = true := by
  dsimp only [t40395, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t72642_ok]
  decide +kernel
def t40394 : CertTree := (.advance 5 7 t72641)
theorem t40394_ok : checkTreeNode 11 72 9 [1,2,0,7,0,4,5,8,0,6] [] [] t40394 = true := by
  dsimp only [t40394, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t72641_ok]
  decide +kernel
def t40393 : CertTree := (.advance 5 7 t72640)
theorem t40393_ok : checkTreeNode 11 72 9 [1,2,0,7,8,4,5,0,0,6] [] [] t40393 = true := by
  dsimp only [t40393, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t72640_ok]
  decide +kernel
def t40392 : CertTree := (.dual 2 [(1,p 0x1544841c314a)] [])
theorem t40392_ok : checkTreeNode 11 72 9 [1,2,8,7,0,4,5,0,0,6] [] [] t40392 = true := by
  decide +kernel
def t40391 : CertTree := (.dual 30 [(1,p 0xaaa520e290622394834518828c2),(2,p 0xaaa520e21061e31482c418820c2),(2,p 0x1529081a29481c318818c2),(1,p 0xa4a4294a)] [])
theorem t40391_ok : checkTreeNode 11 72 9 [1,2,0,7,0,4,5,0,0,6] [8] [] t40391 = true := by
  decide +kernel
def t40390 : CertTree := (.conflictDup 6 8 8 10)
theorem t40390_ok : checkTreeNode 11 72 9 [1,2,0,0,0,4,5,8,6,7] [] [] t40390 = true := by
  decide +kernel
def t40389 : CertTree := (.advance 5 7 t72639)
theorem t40389_ok : checkTreeNode 11 72 9 [1,2,0,0,8,4,5,0,6,7] [] [] t40389 = true := by
  dsimp only [t40389, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t72639_ok]
  decide +kernel
def t40388 : CertTree := (.advance 5 7 t72638)
theorem t40388_ok : checkTreeNode 11 72 9 [1,2,0,8,0,4,5,0,6,7] [] [] t40388 = true := by
  dsimp only [t40388, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t72638_ok]
  decide +kernel
def t40387 : CertTree := (.dual 4 [(1,p 0x1321071a2108),(1,p 0x2108162108),(1,p 0x162108),(1,p 0x2108)] [])
theorem t40387_ok : checkTreeNode 11 72 9 [1,2,8,0,0,4,5,0,6,7] [] [] t40387 = true := by
  decide +kernel
def t40386 : CertTree := (.dual 30 [(1,p 0x54a41c520c44f34518828c2),(2,p 0x54a41c420c3cd2c418820c2),(2,p 0x521034b1c318818c2),(1,p 0x162108)] [])
theorem t40386_ok : checkTreeNode 11 72 9 [1,2,0,0,0,4,5,0,6,7] [8] [] t40386 = true := by
  decide +kernel
def t40385 : CertTree := (.advance 5 7 t72637)
theorem t40385_ok : checkTreeNode 11 72 9 [1,2,0,0,7,4,5,0,6,8] [] [] t40385 = true := by
  dsimp only [t40385, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t72637_ok]
  decide +kernel
def t40384 : CertTree := (.dual 30 [(1,p 0x54a5245290294714a30f34518828c2),(2,p 0x2a5292294814a38d2c418820c2),(2,p 0x15294914a40b1c318818c2),(1,p 0x54a5242108),(9,p 0x5294)] [])
theorem t40384_ok : checkTreeNode 11 72 9 [1,2,0,0,7,4,5,8,6,0] [] [] t40384 = true := by
  decide +kernel
def t40383 : CertTree := (.dual 12 [(1,p 0xa94a4952907148309414420834618830c2)] [])
theorem t40383_ok : checkTreeNode 11 72 9 [1,2,0,8,7,4,5,0,6,0] [] [] t40383 = true := by
  decide +kernel
def t40382 : CertTree := (.conflictDup 0 3 4 6)
theorem t40382_ok : checkTreeNode 11 72 9 [1,2,8,0,7,4,5,0,6,0] [] [] t40382 = true := by
  decide +kernel
def t40381 : CertTree := (.dual 30 [(1,p 0x1529492a520e290610828f34518828c2),(2,p 0xa94a495290710830d2c418820c2),(2,p 0x15294914840b1c318818c2),(1,p 0x54a5242108),(9,p 0x5294)] [])
theorem t40381_ok : checkTreeNode 11 72 9 [1,2,0,0,7,4,5,0,6,0] [8] [] t40381 = true := by
  decide +kernel
def t40380 : CertTree := (.advance 5 7 t72636)
theorem t40380_ok : checkTreeNode 11 72 9 [1,2,0,7,0,4,5,0,6,8] [] [] t40380 = true := by
  dsimp only [t40380, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t72636_ok]
  decide +kernel
def t40379 : CertTree := (.dual 10002 [(833,p 0x54a5245290294722394824418820c2),(834,p 0x54a524529029471e314824418820c2)] [])
theorem t40379_ok : checkTreeNode 11 72 9 [1,2,0,7,0,4,5,8,6,0] [] [] t40379 = true := by
  decide +kernel
def t40378 : CertTree := (.dual 12 [(1,p 0xa94a4952907148309414420834618830c2)] [])
theorem t40378_ok : checkTreeNode 11 72 9 [1,2,0,7,8,4,5,0,6,0] [] [] t40378 = true := by
  decide +kernel
def t40377 : CertTree := (.dual 10000 [(385,p 0xa94a495290712830f1ca40e51852882942),(1153,p 0x2a529254941c420c3462902946),(5000,p 0x5294)] [])
theorem t40377_ok : checkTreeNode 11 72 9 [1,2,8,7,0,4,5,0,6,0] [] [] t40377 = true := by
  decide +kernel
def t40376 : CertTree := (.dual 30 [(1,p 0x1529492a520e290622394834518828c2),(2,p 0x1529492a520e21061e31482c418820c2),(2,p 0x2a529229081a29481c318818c2),(1,p 0x54a524294a),(9,p 0x5294)] [])
theorem t40376_ok : checkTreeNode 11 72 9 [1,2,0,7,0,4,5,0,6,0] [8] [] t40376 = true := by
  decide +kernel
def t40375 : CertTree := (.conflictDup 4 7 8 10)
theorem t40375_ok : checkTreeNode 11 72 9 [1,2,0,0,6,4,5,0,8,7] [] [] t40375 = true := by
  decide +kernel
def t40374 : CertTree := (.dual 9998 [(444,p 0x54a4a0524e292612929134618830c2),(667,p 0x15292812938d1c318818c2),(889,p 0xa92940b1c318818c2)] [])
theorem t40374_ok : checkTreeNode 11 72 9 [1,2,0,0,6,4,5,8,0,7] [] [] t40374 = true := by
  decide +kernel
def t40373 : CertTree := (.dual 10005 [(667,p 0x555290714830941442083c718838c2),(2000,p 0x264210),(2000,p 0x4a52)] [])
theorem t40373_ok : checkTreeNode 11 72 9 [1,2,0,8,6,4,5,0,0,7] [] [] t40373 = true := by
  decide +kernel
def t40372 : CertTree := (.conflictDup 1 3 4 6)
theorem t40372_ok : checkTreeNode 11 72 9 [1,2,8,0,6,4,5,0,0,7] [] [] t40372 = true := by
  decide +kernel
def t40371 : CertTree := (.dual 30 [(1,p 0xaaa520e290610828f34518828c2),(2,p 0x555290710830d2c418820c2),(2,p 0xa94840b1c318818c2),(1,p 0xa4a42108)] [])
theorem t40371_ok : checkTreeNode 11 72 9 [1,2,0,0,6,4,5,0,0,7] [8] [] t40371 = true := by
  decide +kernel
def t40370 : CertTree := (.conflictDup 4 7 8 10)
theorem t40370_ok : checkTreeNode 11 72 9 [1,2,0,0,6,4,5,0,7,8] [] [] t40370 = true := by
  decide +kernel
def t40369 : CertTree := (.conflictDup 4 7 7 9)
theorem t40369_ok : checkTreeNode 11 72 9 [1,2,0,0,6,4,5,8,7,0] [] [] t40369 = true := by
  decide +kernel
def t40368 : CertTree := (.dual 12 [(1,p 0xa94a4952907148309414420834618830c2)] [])
theorem t40368_ok : checkTreeNode 11 72 9 [1,2,0,8,6,4,5,0,7,0] [] [] t40368 = true := by
  decide +kernel
def t40367 : CertTree := (.conflictDup 1 3 4 6)
theorem t40367_ok : checkTreeNode 11 72 9 [1,2,8,0,6,4,5,0,7,0] [] [] t40367 = true := by
  decide +kernel
def t40366 : CertTree := (.dual 30 [(1,p 0x1529492a520e290610828f34518828c2),(2,p 0xa94a495290710830d2c418820c2),(2,p 0x15294914840b1c318818c2),(1,p 0x54a5242108),(9,p 0x5294)] [])
theorem t40366_ok : checkTreeNode 11 72 9 [1,2,0,0,6,4,5,0,7,0] [8] [] t40366 = true := by
  decide +kernel
def t40365 : CertTree := (.advance 5 7 t72635)
theorem t40365_ok : checkTreeNode 11 72 9 [1,2,0,6,0,4,5,0,8,7] [] [] t40365 = true := by
  dsimp only [t40365, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t72635_ok]
  decide +kernel
def t40364 : CertTree := (.advance 5 7 t72634)
theorem t40364_ok : checkTreeNode 11 72 9 [1,2,0,6,0,4,5,8,0,7] [] [] t40364 = true := by
  dsimp only [t40364, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t72634_ok]
  decide +kernel
def t40363 : CertTree := (.dual 10005 [(667,p 0x555290714830941442083c718838c2),(2000,p 0x264210),(2000,p 0x4a52)] [])
theorem t40363_ok : checkTreeNode 11 72 9 [1,2,0,6,8,4,5,0,0,7] [] [] t40363 = true := by
  decide +kernel
def t40362 : CertTree := (.dual 8 [(1,p 0xaaa420e3452902946),(1,p 0x1544841c314a),(2,p 0x4c8420294a)] [])
theorem t40362_ok : checkTreeNode 11 72 9 [1,2,8,6,0,4,5,0,0,7] [] [] t40362 = true := by
  decide +kernel
def t40361 : CertTree := (.dual 30 [(1,p 0xaaa520e290622394834518828c2),(2,p 0xaaa520e21061e31482c418820c2),(2,p 0x1529081a29481c318818c2),(1,p 0xa4a4294a)] [])
theorem t40361_ok : checkTreeNode 11 72 9 [1,2,0,6,0,4,5,0,0,7] [8] [] t40361 = true := by
  decide +kernel
def t40360 : CertTree := (.advance 5 7 t72633)
theorem t40360_ok : checkTreeNode 11 72 9 [1,2,0,6,0,4,5,0,7,8] [] [] t40360 = true := by
  dsimp only [t40360, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t72633_ok]
  decide +kernel
def t40359 : CertTree := (.dual 10002 [(833,p 0x54a5245290294722394824418820c2),(834,p 0x54a524529029471e314824418820c2)] [])
theorem t40359_ok : checkTreeNode 11 72 9 [1,2,0,6,0,4,5,8,7,0] [] [] t40359 = true := by
  decide +kernel
def t40358 : CertTree := (.dual 12 [(1,p 0xa94a4952907148309414420834618830c2)] [])
theorem t40358_ok : checkTreeNode 11 72 9 [1,2,0,6,8,4,5,0,7,0] [] [] t40358 = true := by
  decide +kernel
def t40357 : CertTree := (.dual 30 [(1,p 0xa94a49529071483111ca40c51852882942),(2,p 0x2a529254a41c420c3c62902946),(2,p 0x2a529229081a2948),(1,p 0x54a524294a),(9,p 0x5294)] [])
theorem t40357_ok : checkTreeNode 11 72 9 [1,2,8,6,0,4,5,0,7,0] [] [] t40357 = true := by
  decide +kernel
def t40356 : CertTree := (.dual 30 [(1,p 0x1529492a520e290622394834518828c2),(2,p 0x1529492a520e21061e31482c418820c2),(2,p 0x2a529229081a29481c318818c2),(1,p 0x54a524294a),(9,p 0x5294)] [])
theorem t40356_ok : checkTreeNode 11 72 9 [1,2,0,6,0,4,5,0,7,0] [8] [] t40356 = true := by
  decide +kernel
def t19415 : CertTree := (.branch false t40406 [(2,t40407),(3,t40408),(4,t40409),(7,t40410)])
theorem t19415_ok : checkTreeNode 11 72 8 [1,2,0,0,0,4,5,0,7,6] [] [] t19415 = true := by
  dsimp only [t19415, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t40406_ok,t40407_ok,t40408_ok,t40409_ok,t40410_ok]
  decide +kernel
def t19414 : CertTree := (.branch false t40401 [(2,t40402),(3,t40403),(4,t40404),(8,t40405)])
theorem t19414_ok : checkTreeNode 11 72 8 [1,2,0,0,0,4,5,7,0,6] [] [] t19414 = true := by
  dsimp only [t19414, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t40401_ok,t40402_ok,t40403_ok,t40404_ok,t40405_ok]
  decide +kernel
def t19413 : CertTree := (.branch false t40396 [(2,t40397),(3,t40398),(7,t40399),(8,t40400)])
theorem t19413_ok : checkTreeNode 11 72 8 [1,2,0,0,7,4,5,0,0,6] [] [] t19413 = true := by
  dsimp only [t19413, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t40396_ok,t40397_ok,t40398_ok,t40399_ok,t40400_ok]
  decide +kernel
def t19412 : CertTree := (.branch false t40391 [(2,t40392),(4,t40393),(7,t40394),(8,t40395)])
theorem t19412_ok : checkTreeNode 11 72 8 [1,2,0,7,0,4,5,0,0,6] [] [] t19412 = true := by
  dsimp only [t19412, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t40391_ok,t40392_ok,t40393_ok,t40394_ok,t40395_ok]
  decide +kernel
def t19411 : CertTree := (.conflictDup 1 3 5 7)
theorem t19411_ok : checkTreeNode 11 72 8 [1,2,7,0,0,4,5,0,0,6] [] [] t19411 = true := by
  decide +kernel
def t19410 : CertTree := (.dual 30 [(1,p 0x1554a41c520c44f34518828c2),(2,p 0x1554a41c420c3cd2c418820c2),(2,p 0x2a521034b1c318818c2),(1,p 0x2929162108)] [])
theorem t19410_ok : checkTreeNode 11 72 8 [1,2,0,0,0,4,5,0,0,6] [7] [] t19410 = true := by
  decide +kernel
def t19409 : CertTree := (.branch false t40386 [(2,t40387),(3,t40388),(4,t40389),(7,t40390)])
theorem t19409_ok : checkTreeNode 11 72 8 [1,2,0,0,0,4,5,0,6,7] [] [] t19409 = true := by
  dsimp only [t19409, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t40386_ok,t40387_ok,t40388_ok,t40389_ok,t40390_ok]
  decide +kernel
def t19408 : CertTree := (.dual 6 [(1,p 0x15294914a40a51c528c44d24418820c2)] [])
theorem t19408_ok : checkTreeNode 11 72 8 [1,2,0,0,0,4,5,7,6,0] [] [] t19408 = true := by
  decide +kernel
def t19407 : CertTree := (.branch false t40381 [(2,t40382),(3,t40383),(7,t40384),(9,t40385)])
theorem t19407_ok : checkTreeNode 11 72 8 [1,2,0,0,7,4,5,0,6,0] [] [] t19407 = true := by
  dsimp only [t19407, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t40381_ok,t40382_ok,t40383_ok,t40384_ok,t40385_ok]
  decide +kernel
def t19406 : CertTree := (.branch false t40376 [(2,t40377),(4,t40378),(7,t40379),(9,t40380)])
theorem t19406_ok : checkTreeNode 11 72 8 [1,2,0,7,0,4,5,0,6,0] [] [] t19406 = true := by
  dsimp only [t19406, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t40376_ok,t40377_ok,t40378_ok,t40379_ok,t40380_ok]
  decide +kernel
def t19405 : CertTree := (.conflictDup 1 3 5 7)
theorem t19405_ok : checkTreeNode 11 72 8 [1,2,7,0,0,4,5,0,6,0] [] [] t19405 = true := by
  decide +kernel
def t19404 : CertTree := (.dual 30 [(1,p 0x2a529254a41c520c44f34518828c2),(2,p 0x2a529254a41c420c3cd2c418820c2),(2,p 0x54a524521034b1c318818c2),(1,p 0x152949162108),(9,p 0x5294)] [])
theorem t19404_ok : checkTreeNode 11 72 8 [1,2,0,0,0,4,5,0,6,0] [7] [] t19404 = true := by
  decide +kernel
def t19403 : CertTree := (.branch false t40371 [(2,t40372),(3,t40373),(7,t40374),(8,t40375)])
theorem t19403_ok : checkTreeNode 11 72 8 [1,2,0,0,6,4,5,0,0,7] [] [] t19403 = true := by
  dsimp only [t19403, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t40371_ok,t40372_ok,t40373_ok,t40374_ok,t40375_ok]
  decide +kernel
def t19402 : CertTree := (.branch false t40366 [(2,t40367),(3,t40368),(7,t40369),(9,t40370)])
theorem t19402_ok : checkTreeNode 11 72 8 [1,2,0,0,6,4,5,0,7,0] [] [] t19402 = true := by
  dsimp only [t19402, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t40366_ok,t40367_ok,t40368_ok,t40369_ok,t40370_ok]
  decide +kernel
def t19401 : CertTree := (.dual 9998 [(571,p 0x1554a4a0524e292614928f34618830c2),(858,p 0x2aa94940d1c318818c2),(285,p 0x1529290e18c4),(286,p 0x2a4a52),(2857,p 0x5294)] [])
theorem t19401_ok : checkTreeNode 11 72 8 [1,2,0,0,6,4,5,7,0,0] [] [] t19401 = true := by
  decide +kernel
def t19400 : CertTree := (.dual 10 [(1,p 0xaaaa94838a418420a34518828c2),(2,p 0x2a4a52)] [])
theorem t19400_ok : checkTreeNode 11 72 8 [1,2,0,7,6,4,5,0,0,0] [] [] t19400 = true := by
  decide +kernel
def t19399 : CertTree := (.conflictDup 1 3 5 7)
theorem t19399_ok : checkTreeNode 11 72 8 [1,2,7,0,6,4,5,0,0,0] [] [] t19399 = true := by
  decide +kernel
def t19398 : CertTree := (.dual 30 [(1,p 0x2aaaa520e290610828f34518828c2),(2,p 0x15555290710830d2c418820c2),(2,p 0x2aa94840b1c318818c2),(1,p 0x54a4a42108),(9,p 0x5294)] [])
theorem t19398_ok : checkTreeNode 11 72 8 [1,2,0,0,6,4,5,0,0,0] [7] [] t19398 = true := by
  decide +kernel
def t19397 : CertTree := (.branch false t40361 [(2,t40362),(4,t40363),(7,t40364),(8,t40365)])
theorem t19397_ok : checkTreeNode 11 72 8 [1,2,0,6,0,4,5,0,0,7] [] [] t19397 = true := by
  dsimp only [t19397, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t40361_ok,t40362_ok,t40363_ok,t40364_ok,t40365_ok]
  decide +kernel
def t19396 : CertTree := (.branch false t40356 [(2,t40357),(4,t40358),(7,t40359),(9,t40360)])
theorem t19396_ok : checkTreeNode 11 72 8 [1,2,0,6,0,4,5,0,7,0] [] [] t19396 = true := by
  dsimp only [t19396, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t40356_ok,t40357_ok,t40358_ok,t40359_ok,t40360_ok]
  decide +kernel
def t19395 : CertTree := (.dual 10002 [(833,p 0x1554a4a0524e252622394824418820c2),(834,p 0xaaa525025271e314824418820c2)] [])
theorem t19395_ok : checkTreeNode 11 72 8 [1,2,0,6,0,4,5,7,0,0] [] [] t19395 = true := by
  decide +kernel
def t19394 : CertTree := (.dual 10 [(1,p 0xaaaa94838a418420a34518828c2),(2,p 0x2a4a52)] [])
theorem t19394_ok : checkTreeNode 11 72 8 [1,2,0,6,7,4,5,0,0,0] [] [] t19394 = true := by
  decide +kernel
def t19393 : CertTree := (.conflictDup 1 3 5 7)
theorem t19393_ok : checkTreeNode 11 72 8 [1,2,7,6,0,4,5,0,0,0] [] [] t19393 = true := by
  decide +kernel
def t19392 : CertTree := (.dual 30 [(1,p 0x2aaaa520e290622394834518828c2),(2,p 0x2aaaa520e21061e31482c418820c2),(2,p 0x55529081a29481c318818c2),(1,p 0x54a4a4294a),(9,p 0x5294)] [])
theorem t19392_ok : checkTreeNode 11 72 8 [1,2,0,6,0,4,5,0,0,0] [7] [] t19392 = true := by
  decide +kernel
def t7023 : CertTree := (.branch false t19410 [(2,t19411),(3,t19412),(4,t19413),(7,t19414),(8,t19415)])
theorem t7023_ok : checkTreeNode 11 72 7 [1,2,0,0,0,4,5,0,0,6] [] [] t7023 = true := by
  dsimp only [t7023, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t19410_ok,t19411_ok,t19412_ok,t19413_ok,t19414_ok,t19415_ok]
  decide +kernel
def t7022 : CertTree := (.branch false t19404 [(2,t19405),(3,t19406),(4,t19407),(7,t19408),(9,t19409)])
theorem t7022_ok : checkTreeNode 11 72 7 [1,2,0,0,0,4,5,0,6,0] [] [] t7022 = true := by
  dsimp only [t7022, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t19404_ok,t19405_ok,t19406_ok,t19407_ok,t19408_ok,t19409_ok]
  decide +kernel
def t7021 : CertTree := (.dual 6 [(1,p 0x2aa94940949c4a4c44d24418820c2)] [])
theorem t7021_ok : checkTreeNode 11 72 7 [1,2,0,0,0,4,5,6,0,0] [] [] t7021 = true := by
  decide +kernel
def t7020 : CertTree := (.branch false t19398 [(2,t19399),(3,t19400),(7,t19401),(8,t19402),(9,t19403)])
theorem t7020_ok : checkTreeNode 11 72 7 [1,2,0,0,6,4,5,0,0,0] [] [] t7020 = true := by
  dsimp only [t7020, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t19398_ok,t19399_ok,t19400_ok,t19401_ok,t19402_ok,t19403_ok]
  decide +kernel
def t7019 : CertTree := (.branch false t19392 [(2,t19393),(4,t19394),(7,t19395),(8,t19396),(9,t19397)])
theorem t7019_ok : checkTreeNode 11 72 7 [1,2,0,6,0,4,5,0,0,0] [] [] t7019 = true := by
  dsimp only [t7019, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t19392_ok,t19393_ok,t19394_ok,t19395_ok,t19396_ok,t19397_ok]
  decide +kernel
def t7018 : CertTree := (.conflictDup 0 3 5 7)
theorem t7018_ok : checkTreeNode 11 72 7 [1,2,6,0,0,4,5,0,0,0] [] [] t7018 = true := by
  decide +kernel
def t7017 : CertTree := (.dual 30 [(1,p 0x55554a41c520c44f34518828c2),(2,p 0x55554a41c420c3cd2c418820c2),(2,p 0xaaa521034b1c318818c2),(1,p 0x152929162108),(9,p 0x5294)] [])
theorem t7017_ok : checkTreeNode 11 72 7 [1,2,0,0,0,4,5,0,0,0] [6] [] t7017 = true := by
  decide +kernel
def t1995 : CertTree := (.branch false t7017 [(2,t7018),(3,t7019),(4,t7020),(7,t7021),(8,t7022),(9,t7023)])
theorem t1995_ok : checkTreeNode 11 72 6 [1,2,0,0,0,4,5,0,0,0] [] [] t1995 = true := by
  dsimp only [t1995, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t7017_ok,t7018_ok,t7019_ok,t7020_ok,t7021_ok,t7022_ok,t7023_ok]
  decide +kernel
end Pure11L72
