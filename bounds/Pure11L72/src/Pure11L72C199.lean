import Pure11L72C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000

namespace Pure11L72
open LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge
open LeapsInBounds.Golomb
def t224222 : CertTree := (.conflictDup 4 7 7 9)
theorem t224222_ok : checkTreeNode 11 72 15 [4,1,11,13,7,8,2,14,3,6] [] [] t224222 = true := by
  decide +kernel
def t224221 : CertTree := (.dual 30 [(1,p 0xa94838a418420a),(2,p 0x54a41c420c),(2,p 0x5210)] [])
theorem t224221_ok : checkTreeNode 11 72 15 [4,1,11,13,7,8,2,0,3,6] [14] [] t224221 = true := by
  decide +kernel
def t216269 : CertTree := (.conflictDup 0 3 7 9)
theorem t216269_ok : checkTreeNode 11 72 14 [4,1,11,0,7,8,2,13,3,6] [] [] t216269 = true := by
  decide +kernel
def t216268 : CertTree := (.branch false t224221 [(7,t224222)])
theorem t216268_ok : checkTreeNode 11 72 14 [4,1,11,13,7,8,2,0,3,6] [] [] t216268 = true := by
  dsimp only [t216268, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t224221_ok,t224222_ok]
  decide +kernel
def t216267 : CertTree := (.dual 30 [(1,p 0x15290714830841478c41852082902),(2,p 0xa94838841868a41842082102),(2,p 0xa4202908),(1,p 0x2108)] [])
theorem t216267_ok : checkTreeNode 11 72 14 [4,1,11,0,7,8,2,0,3,6] [13] [] t216267 = true := by
  decide +kernel
def t216266 : CertTree := (.conflictDup 0 3 7 9)
theorem t216266_ok : checkTreeNode 11 72 14 [4,1,11,7,0,8,2,13,3,6] [] [] t216266 = true := by
  decide +kernel
def t216265 : CertTree := (.conflictDup 0 4 4 7)
theorem t216265_ok : checkTreeNode 11 72 14 [4,1,11,7,13,8,2,0,3,6] [] [] t216265 = true := by
  decide +kernel
def t216264 : CertTree := (.dual 30 [(1,p 0x1529071483111ca40c51852882942),(2,p 0x54a41c420c3c62902946),(2,p 0x29081a2948),(1,p 0x294a)] [])
theorem t216264_ok : checkTreeNode 11 72 14 [4,1,11,7,0,8,2,0,3,6] [13] [] t216264 = true := by
  decide +kernel
def t199900 : CertTree := (.conflictDup 4 7 7 9)
theorem t199900_ok : checkTreeNode 11 72 13 [6,1,0,10,4,9,2,12,3,5] [] [] t199900 = true := by
  decide +kernel
def t199899 : CertTree := (.conflictDup 1 3 4 6)
theorem t199899_ok : checkTreeNode 11 72 13 [6,1,12,10,4,9,2,0,3,5] [] [] t199899 = true := by
  decide +kernel
def t199898 : CertTree := (.dual 30 [(1,p 0xa94838a418420a34518828c2),(2,p 0x54a41c420c2c418820c2),(2,p 0x52101c318818c2)] [])
theorem t199898_ok : checkTreeNode 11 72 13 [6,1,0,10,4,9,2,0,3,5] [12] [] t199898 = true := by
  decide +kernel
def t199897 : CertTree := (.conflictDup 4 6 7 9)
theorem t199897_ok : checkTreeNode 11 72 13 [6,1,9,0,4,11,2,12,3,5] [] [] t199897 = true := by
  decide +kernel
def t199896 : CertTree := (.conflictDup 0 3 3 5)
theorem t199896_ok : checkTreeNode 11 72 13 [6,1,9,12,4,11,2,0,3,5] [] [] t199896 = true := by
  decide +kernel
def t199895 : CertTree := (.dual 30 [(1,p 0x15290714830841478c41852082902),(2,p 0xa94838841868a41842082102),(2,p 0xa4202908),(1,p 0x2108)] [])
theorem t199895_ok : checkTreeNode 11 72 13 [6,1,9,0,4,11,2,0,3,5] [12] [] t199895 = true := by
  decide +kernel
def t199894 : CertTree := (.conflictDup 2 4 7 10)
theorem t199894_ok : checkTreeNode 11 72 13 [6,1,9,11,4,0,2,12,3,5] [] [] t199894 = true := by
  decide +kernel
def t199893 : CertTree := (.conflictDup 0 3 4 6)
theorem t199893_ok : checkTreeNode 11 72 13 [6,1,9,11,4,12,2,0,3,5] [] [] t199893 = true := by
  decide +kernel
def t199892 : CertTree := (.dual 30 [(1,p 0x54a41ca9062873103186),(2,p 0x2a520e4473143188),(2,p 0x29081e318a),(1,p 0x318c)] [])
theorem t199892_ok : checkTreeNode 11 72 13 [6,1,9,11,4,0,2,0,3,5] [12] [] t199892 = true := by
  decide +kernel
def t199891 : CertTree := (.conflictDup 4 6 7 9)
theorem t199891_ok : checkTreeNode 11 72 13 [5,1,8,0,4,11,2,12,3,7] [] [] t199891 = true := by
  decide +kernel
def t199890 : CertTree := (.dual 11 [(1,p 0x54a41c4a0c),(3,p 0x4210)] [])
theorem t199890_ok : checkTreeNode 11 72 13 [5,1,8,12,4,11,2,0,3,7] [] [] t199890 = true := by
  decide +kernel
def t199889 : CertTree := (.dual 30 [(1,p 0x15290714830841478c41852082902),(2,p 0xa94838841868a41842082102),(2,p 0xa4202908),(1,p 0x2108)] [])
theorem t199889_ok : checkTreeNode 11 72 13 [5,1,8,0,4,11,2,0,3,7] [12] [] t199889 = true := by
  decide +kernel
def t199888 : CertTree := (.conflictDup 4 6 7 9)
theorem t199888_ok : checkTreeNode 11 72 13 [4,1,0,11,7,8,2,12,3,6] [] [] t199888 = true := by
  decide +kernel
def t199887 : CertTree := (.conflictDup 0 3 4 7)
theorem t199887_ok : checkTreeNode 11 72 13 [4,1,12,11,7,8,2,0,3,6] [] [] t199887 = true := by
  decide +kernel
def t199886 : CertTree := (.dual 30 [(1,p 0xa94838a418420a34518828c2),(2,p 0x54a41c420c2c418820c2),(2,p 0x52101c318818c2)] [])
theorem t199886_ok : checkTreeNode 11 72 13 [4,1,0,11,7,8,2,0,3,6] [12] [] t199886 = true := by
  decide +kernel
def t199885 : CertTree := (.branch false t216267 [(3,t216268),(7,t216269)])
theorem t199885_ok : checkTreeNode 11 72 13 [4,1,11,0,7,8,2,0,3,6] [] [] t199885 = true := by
  dsimp only [t199885, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t216267_ok,t216268_ok,t216269_ok]
  decide +kernel
def t199884 : CertTree := (.conflictDup 4 7 7 10)
theorem t199884_ok : checkTreeNode 11 72 13 [4,1,0,7,11,8,2,12,3,6] [] [] t199884 = true := by
  decide +kernel
def t199883 : CertTree := (.conflictDup 2 4 4 6)
theorem t199883_ok : checkTreeNode 11 72 13 [4,1,12,7,11,8,2,0,3,6] [] [] t199883 = true := by
  decide +kernel
def t199882 : CertTree := (.dual 30 [(1,p 0xa94838a418420a34518828c2),(2,p 0x54a41c420c2c418820c2),(2,p 0x52101c318818c2)] [])
theorem t199882_ok : checkTreeNode 11 72 13 [4,1,0,7,11,8,2,0,3,6] [12] [] t199882 = true := by
  decide +kernel
def t199881 : CertTree := (.branch false t216264 [(4,t216265),(7,t216266)])
theorem t199881_ok : checkTreeNode 11 72 13 [4,1,11,7,0,8,2,0,3,6] [] [] t199881 = true := by
  dsimp only [t199881, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t216264_ok,t216265_ok,t216266_ok]
  decide +kernel
def t199880 : CertTree := (.conflictDup 4 6 7 9)
theorem t199880_ok : checkTreeNode 11 72 13 [4,1,0,11,9,6,2,12,3,7] [] [] t199880 = true := by
  decide +kernel
def t199879 : CertTree := (.conflictDup 0 3 4 7)
theorem t199879_ok : checkTreeNode 11 72 13 [4,1,12,11,9,6,2,0,3,7] [] [] t199879 = true := by
  decide +kernel
def t199878 : CertTree := (.dual 30 [(1,p 0xa94838a418420a34518828c2),(2,p 0x54a41c420c2c418820c2),(2,p 0x52101c318818c2)] [])
theorem t199878_ok : checkTreeNode 11 72 13 [4,1,0,11,9,6,2,0,3,7] [12] [] t199878 = true := by
  decide +kernel
def t199877 : CertTree := (.conflictDup 4 6 6 9)
theorem t199877_ok : checkTreeNode 11 72 13 [4,1,0,9,11,6,2,12,3,7] [] [] t199877 = true := by
  decide +kernel
def t199876 : CertTree := (.conflictDup 0 3 4 6)
theorem t199876_ok : checkTreeNode 11 72 13 [4,1,12,9,11,6,2,0,3,7] [] [] t199876 = true := by
  decide +kernel
def t199875 : CertTree := (.dual 30 [(1,p 0xa94838a418420a34518828c2),(2,p 0x54a41c420c2c418820c2),(2,p 0x52101c318818c2)] [])
theorem t199875_ok : checkTreeNode 11 72 13 [4,1,0,9,11,6,2,0,3,7] [12] [] t199875 = true := by
  decide +kernel
def t199874 : CertTree := (.conflictDup 4 6 7 9)
theorem t199874_ok : checkTreeNode 11 72 13 [4,1,0,8,6,9,2,12,3,7] [] [] t199874 = true := by
  decide +kernel
def t199873 : CertTree := (.conflictDup 0 3 4 7)
theorem t199873_ok : checkTreeNode 11 72 13 [4,1,12,8,6,9,2,0,3,7] [] [] t199873 = true := by
  decide +kernel
def t199872 : CertTree := (.dual 30 [(1,p 0xa94838a418420a34518828c2),(2,p 0x54a41c420c2c418820c2),(2,p 0x52101c318818c2)] [])
theorem t199872_ok : checkTreeNode 11 72 13 [4,1,0,8,6,9,2,0,3,7] [12] [] t199872 = true := by
  decide +kernel
def t199871 : CertTree := (.conflictDup 0 4 6 10)
theorem t199871_ok : checkTreeNode 11 72 13 [4,1,8,11,6,0,2,12,3,7] [] [] t199871 = true := by
  decide +kernel
def t199870 : CertTree := (.conflictDup 1 4 4 7)
theorem t199870_ok : checkTreeNode 11 72 13 [4,1,8,11,6,12,2,0,3,7] [] [] t199870 = true := by
  decide +kernel
def t199869 : CertTree := (.dual 30 [(1,p 0x54a41ca9062873103186),(2,p 0x2a520e4473143188),(2,p 0x29081e318a),(1,p 0x318c)] [])
theorem t199869_ok : checkTreeNode 11 72 13 [4,1,8,11,6,0,2,0,3,7] [12] [] t199869 = true := by
  decide +kernel
def t199868 : CertTree := (.conflictDup 4 6 6 9)
theorem t199868_ok : checkTreeNode 11 72 13 [4,1,0,6,8,9,2,12,3,7] [] [] t199868 = true := by
  decide +kernel
def t199867 : CertTree := (.conflictDup 1 4 4 7)
theorem t199867_ok : checkTreeNode 11 72 13 [4,1,12,6,8,9,2,0,3,7] [] [] t199867 = true := by
  decide +kernel
def t199866 : CertTree := (.dual 30 [(1,p 0xa94838a418420a34518828c2),(2,p 0x54a41c420c2c418820c2),(2,p 0x52101c318818c2)] [])
theorem t199866_ok : checkTreeNode 11 72 13 [4,1,0,6,8,9,2,0,3,7] [12] [] t199866 = true := by
  decide +kernel
def t172750 : CertTree := (.branch false t199898 [(2,t199899),(7,t199900)])
theorem t172750_ok : checkTreeNode 11 72 12 [6,1,0,10,4,9,2,0,3,5] [] [] t172750 = true := by
  dsimp only [t172750, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t199898_ok,t199899_ok,t199900_ok]
  decide +kernel
def t172749 : CertTree := (.conflictDup 4 6 7 9)
theorem t172749_ok : checkTreeNode 11 72 12 [6,1,0,9,4,10,2,11,3,5] [] [] t172749 = true := by
  decide +kernel
def t172748 : CertTree := (.conflictDup 1 3 5 7)
theorem t172748_ok : checkTreeNode 11 72 12 [6,1,11,9,4,10,2,0,3,5] [] [] t172748 = true := by
  decide +kernel
def t172747 : CertTree := (.dual 30 [(1,p 0xa94838a418420a34518828c2),(2,p 0x54a41c420c2c418820c2),(2,p 0x52101c318818c2)] [])
theorem t172747_ok : checkTreeNode 11 72 12 [6,1,0,9,4,10,2,0,3,5] [11] [] t172747 = true := by
  decide +kernel
def t172746 : CertTree := (.conflictDup 0 3 6 9)
theorem t172746_ok : checkTreeNode 11 72 12 [6,1,9,0,4,0,2,11,3,5] [] [] t172746 = true := by
  decide +kernel
def t172745 : CertTree := (.branch false t199895 [(3,t199896),(7,t199897)])
theorem t172745_ok : checkTreeNode 11 72 12 [6,1,9,0,4,11,2,0,3,5] [] [] t172745 = true := by
  dsimp only [t172745, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t199895_ok,t199896_ok,t199897_ok]
  decide +kernel
def t172744 : CertTree := (.branch false t199892 [(5,t199893),(7,t199894)])
theorem t172744_ok : checkTreeNode 11 72 12 [6,1,9,11,4,0,2,0,3,5] [] [] t172744 = true := by
  dsimp only [t172744, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t199892_ok,t199893_ok,t199894_ok]
  decide +kernel
def t172743 : CertTree := (.dual 30 [(1,p 0x2a520e54831478c41852082902),(2,p 0x2a520e44731468a41842082102),(2,p 0x52103c63142908),(1,p 0x63182108)] [])
theorem t172743_ok : checkTreeNode 11 72 12 [6,1,9,0,4,0,2,0,3,5] [11] [] t172743 = true := by
  decide +kernel
def t172742 : CertTree := (.conflictDup 0 3 7 9)
theorem t172742_ok : checkTreeNode 11 72 12 [5,1,8,0,4,0,2,11,3,7] [] [] t172742 = true := by
  decide +kernel
def t172741 : CertTree := (.branch false t199889 [(3,t199890),(7,t199891)])
theorem t172741_ok : checkTreeNode 11 72 12 [5,1,8,0,4,11,2,0,3,7] [] [] t172741 = true := by
  dsimp only [t172741, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t199889_ok,t199890_ok,t199891_ok]
  decide +kernel
def t172740 : CertTree := (.dual 7 [(1,p 0x2a520e4473143988)] [])
theorem t172740_ok : checkTreeNode 11 72 12 [5,1,8,11,4,0,2,0,3,7] [] [] t172740 = true := by
  decide +kernel
def t172739 : CertTree := (.dual 30 [(1,p 0x2a520e54831478c41852082902),(2,p 0x2a520e44731468a41842082102),(2,p 0x52103c63142908),(1,p 0x63182108)] [])
theorem t172739_ok : checkTreeNode 11 72 12 [5,1,8,0,4,0,2,0,3,7] [11] [] t172739 = true := by
  decide +kernel
def t172738 : CertTree := (.dual 30 [(1,p 0xf34518828c2),(2,p 0xd2c418820c2),(2,p 0xb1c318818c2),(1,p 0x2108)] [])
theorem t172738_ok : checkTreeNode 11 72 12 [4,1,0,0,7,8,2,11,3,6] [] [] t172738 = true := by
  decide +kernel
def t172737 : CertTree := (.branch false t199886 [(2,t199887),(7,t199888)])
theorem t172737_ok : checkTreeNode 11 72 12 [4,1,0,11,7,8,2,0,3,6] [] [] t172737 = true := by
  dsimp only [t172737, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t199886_ok,t199887_ok,t199888_ok]
  decide +kernel
def t172736 : CertTree := (.advance 1 3 t199885)
theorem t172736_ok : checkTreeNode 11 72 12 [4,1,11,0,7,8,2,0,3,6] [] [] t172736 = true := by
  dsimp only [t172736, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t199885_ok]
  decide +kernel
def t172735 : CertTree := (.dual 30 [(1,p 0x2a520e290610828f34518828c2),(2,p 0x15290710830d2c418820c2),(2,p 0x14840b1c318818c2),(1,p 0x2108)] [])
theorem t172735_ok : checkTreeNode 11 72 12 [4,1,0,0,7,8,2,0,3,6] [11] [] t172735 = true := by
  decide +kernel
def t172734 : CertTree := (.dual 8 [(1,p 0x2c518820c2)] [])
theorem t172734_ok : checkTreeNode 11 72 12 [4,1,0,8,7,10,2,11,3,6] [] [] t172734 = true := by
  decide +kernel
def t172733 : CertTree := (.conflictDup 1 3 5 7)
theorem t172733_ok : checkTreeNode 11 72 12 [4,1,11,8,7,10,2,0,3,6] [] [] t172733 = true := by
  decide +kernel
def t172732 : CertTree := (.dual 30 [(1,p 0xa94838a418420a34518828c2),(2,p 0x54a41c420c2c418820c2),(2,p 0x52101c318818c2)] [])
theorem t172732_ok : checkTreeNode 11 72 12 [4,1,0,8,7,10,2,0,3,6] [11] [] t172732 = true := by
  decide +kernel
def t172731 : CertTree := (.dual 6 [(1,p 0x1e294824418820c2)] [])
theorem t172731_ok : checkTreeNode 11 72 12 [4,1,0,7,0,8,2,11,3,6] [] [] t172731 = true := by
  decide +kernel
def t172730 : CertTree := (.branch false t199882 [(2,t199883),(7,t199884)])
theorem t172730_ok : checkTreeNode 11 72 12 [4,1,0,7,11,8,2,0,3,6] [] [] t172730 = true := by
  dsimp only [t172730, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t199882_ok,t199883_ok,t199884_ok]
  decide +kernel
def t172729 : CertTree := (.advance 1 3 t199881)
theorem t172729_ok : checkTreeNode 11 72 12 [4,1,11,7,0,8,2,0,3,6] [] [] t172729 = true := by
  dsimp only [t172729, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t199881_ok]
  decide +kernel
def t172728 : CertTree := (.dual 30 [(1,p 0x2a520e290622394834518828c2),(2,p 0x2a520e21061e31482c418820c2),(2,p 0x29081a29481c318818c2),(1,p 0x294a)] [])
theorem t172728_ok : checkTreeNode 11 72 12 [4,1,0,7,0,8,2,0,3,6] [11] [] t172728 = true := by
  decide +kernel
def t172727 : CertTree := (.conflictDup 4 7 7 10)
theorem t172727_ok : checkTreeNode 11 72 12 [4,1,0,7,8,10,2,11,3,6] [] [] t172727 = true := by
  decide +kernel
def t172726 : CertTree := (.conflictDup 1 3 5 7)
theorem t172726_ok : checkTreeNode 11 72 12 [4,1,11,7,8,10,2,0,3,6] [] [] t172726 = true := by
  decide +kernel
def t172725 : CertTree := (.dual 30 [(1,p 0xa94838a418420a34518828c2),(2,p 0x54a41c420c2c418820c2),(2,p 0x52101c318818c2)] [])
theorem t172725_ok : checkTreeNode 11 72 12 [4,1,0,7,8,10,2,0,3,6] [11] [] t172725 = true := by
  decide +kernel
def t172724 : CertTree := (.dual 30 [(1,p 0xf34518828c2),(2,p 0xd2c418820c2),(2,p 0xb1c318818c2),(1,p 0x2108)] [])
theorem t172724_ok : checkTreeNode 11 72 12 [4,1,0,0,9,6,2,11,3,7] [] [] t172724 = true := by
  decide +kernel
def t172723 : CertTree := (.branch false t199878 [(2,t199879),(7,t199880)])
theorem t172723_ok : checkTreeNode 11 72 12 [4,1,0,11,9,6,2,0,3,7] [] [] t172723 = true := by
  dsimp only [t172723, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t199878_ok,t199879_ok,t199880_ok]
  decide +kernel
def t172722 : CertTree := (.dual 4 [(1,p 0x4c941c2108),(3,p 0x2108)] [])
theorem t172722_ok : checkTreeNode 11 72 12 [4,1,11,0,9,6,2,0,3,7] [] [] t172722 = true := by
  decide +kernel
def t172721 : CertTree := (.dual 30 [(1,p 0x2a520e290610828f34518828c2),(2,p 0x15290710830d2c418820c2),(2,p 0x14840b1c318818c2),(1,p 0x2108)] [])
theorem t172721_ok : checkTreeNode 11 72 12 [4,1,0,0,9,6,2,0,3,7] [11] [] t172721 = true := by
  decide +kernel
def t172720 : CertTree := (.dual 6 [(1,p 0x1e294824418820c2)] [])
theorem t172720_ok : checkTreeNode 11 72 12 [4,1,0,9,0,6,2,11,3,7] [] [] t172720 = true := by
  decide +kernel
def t172719 : CertTree := (.branch false t199875 [(2,t199876),(7,t199877)])
theorem t172719_ok : checkTreeNode 11 72 12 [4,1,0,9,11,6,2,0,3,7] [] [] t172719 = true := by
  dsimp only [t172719, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t199875_ok,t199876_ok,t199877_ok]
  decide +kernel
def t172718 : CertTree := (.dual 8 [(1,p 0x2a520e25061e3948),(2,p 0x294a)] [])
theorem t172718_ok : checkTreeNode 11 72 12 [4,1,11,9,0,6,2,0,3,7] [] [] t172718 = true := by
  decide +kernel
def t172717 : CertTree := (.dual 30 [(1,p 0x2a520e290622394834518828c2),(2,p 0x2a520e21061e31482c418820c2),(2,p 0x29081a29481c318818c2),(1,p 0x294a)] [])
theorem t172717_ok : checkTreeNode 11 72 12 [4,1,0,9,0,6,2,0,3,7] [11] [] t172717 = true := by
  decide +kernel
def t172716 : CertTree := (.branch false t199872 [(2,t199873),(7,t199874)])
theorem t172716_ok : checkTreeNode 11 72 12 [4,1,0,8,6,9,2,0,3,7] [] [] t172716 = true := by
  dsimp only [t172716, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t199872_ok,t199873_ok,t199874_ok]
  decide +kernel
def t172715 : CertTree := (.conflictDup 0 3 6 8)
theorem t172715_ok : checkTreeNode 11 72 12 [4,1,8,0,6,0,2,11,3,7] [] [] t172715 = true := by
  decide +kernel
def t172714 : CertTree := (.conflictDup 0 3 5 7)
theorem t172714_ok : checkTreeNode 11 72 12 [4,1,8,0,6,11,2,0,3,7] [] [] t172714 = true := by
  decide +kernel
def t172713 : CertTree := (.branch false t199869 [(5,t199870),(7,t199871)])
theorem t172713_ok : checkTreeNode 11 72 12 [4,1,8,11,6,0,2,0,3,7] [] [] t172713 = true := by
  dsimp only [t172713, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t199869_ok,t199870_ok,t199871_ok]
  decide +kernel
def t172712 : CertTree := (.dual 30 [(1,p 0x2a520e54831478c41852082902),(2,p 0x2a520e44731468a41842082102),(2,p 0x52103c63142908),(1,p 0x63182108)] [])
theorem t172712_ok : checkTreeNode 11 72 12 [4,1,8,0,6,0,2,0,3,7] [11] [] t172712 = true := by
  decide +kernel
def t172711 : CertTree := (.branch false t199866 [(2,t199867),(7,t199868)])
theorem t172711_ok : checkTreeNode 11 72 12 [4,1,0,6,8,9,2,0,3,7] [] [] t172711 = true := by
  dsimp only [t172711, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t199866_ok,t199867_ok,t199868_ok]
  decide +kernel
def t137730 : CertTree := (.conflictDup 4 6 7 9)
theorem t137730_ok : checkTreeNode 11 72 11 [6,1,0,0,4,9,2,10,3,5] [] [] t137730 = true := by
  decide +kernel
def t137729 : CertTree := (.advance 5 7 t172750)
theorem t137729_ok : checkTreeNode 11 72 11 [6,1,0,10,4,9,2,0,3,5] [] [] t137729 = true := by
  dsimp only [t137729, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t172750_ok]
  decide +kernel
def t137728 : CertTree := (.conflictDup 1 3 5 7)
theorem t137728_ok : checkTreeNode 11 72 11 [6,1,10,0,4,9,2,0,3,5] [] [] t137728 = true := by
  decide +kernel
def t137727 : CertTree := (.dual 30 [(1,p 0x2a520e290610828f34518828c2),(2,p 0x15290710830d2c418820c2),(2,p 0x14840b1c318818c2),(1,p 0x2108)] [])
theorem t137727_ok : checkTreeNode 11 72 11 [6,1,0,0,4,9,2,0,3,5] [10] [] t137727 = true := by
  decide +kernel
def t137726 : CertTree := (.conflictDup 3 5 7 9)
theorem t137726_ok : checkTreeNode 11 72 11 [6,1,0,9,4,0,2,10,3,5] [] [] t137726 = true := by
  decide +kernel
def t137725 : CertTree := (.branch false t172747 [(2,t172748),(7,t172749)])
theorem t137725_ok : checkTreeNode 11 72 11 [6,1,0,9,4,10,2,0,3,5] [] [] t137725 = true := by
  dsimp only [t137725, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t172747_ok,t172748_ok,t172749_ok]
  decide +kernel
def t137724 : CertTree := (.dual 7 [(1,p 0x2a520e4473143988)] [])
theorem t137724_ok : checkTreeNode 11 72 11 [6,1,10,9,4,0,2,0,3,5] [] [] t137724 = true := by
  decide +kernel
def t137723 : CertTree := (.dual 30 [(1,p 0x2a520e548314398834518828c2),(2,p 0x2a520e44731431882c418820c2),(2,p 0x29081e318a1c318818c2),(1,p 0x318c)] [])
theorem t137723_ok : checkTreeNode 11 72 11 [6,1,0,9,4,0,2,0,3,5] [10] [] t137723 = true := by
  decide +kernel
def t137722 : CertTree := (.branch false t172743 [(3,t172744),(5,t172745),(7,t172746)])
theorem t137722_ok : checkTreeNode 11 72 11 [6,1,9,0,4,0,2,0,3,5] [] [] t137722 = true := by
  dsimp only [t137722, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t172743_ok,t172744_ok,t172745_ok,t172746_ok]
  decide +kernel
def t137721 : CertTree := (.branch false t172739 [(3,t172740),(5,t172741),(7,t172742)])
theorem t137721_ok : checkTreeNode 11 72 11 [5,1,8,0,4,0,2,0,3,7] [] [] t137721 = true := by
  dsimp only [t137721, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t172739_ok,t172740_ok,t172741_ok,t172742_ok]
  decide +kernel
def t137720 : CertTree := (.branch false t172735 [(2,t172736),(3,t172737),(7,t172738)])
theorem t137720_ok : checkTreeNode 11 72 11 [4,1,0,0,7,8,2,0,3,6] [] [] t137720 = true := by
  dsimp only [t137720, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t172735_ok,t172736_ok,t172737_ok,t172738_ok]
  decide +kernel
def t137719 : CertTree := (.conflictDup 3 5 6 9)
theorem t137719_ok : checkTreeNode 11 72 11 [4,1,0,8,7,0,2,10,3,6] [] [] t137719 = true := by
  decide +kernel
def t137718 : CertTree := (.branch false t172732 [(2,t172733),(7,t172734)])
theorem t137718_ok : checkTreeNode 11 72 11 [4,1,0,8,7,10,2,0,3,6] [] [] t137718 = true := by
  dsimp only [t137718, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t172732_ok,t172733_ok,t172734_ok]
  decide +kernel
def t137717 : CertTree := (.conflictDup 0 3 3 5)
theorem t137717_ok : checkTreeNode 11 72 11 [4,1,10,8,7,0,2,0,3,6] [] [] t137717 = true := by
  decide +kernel
def t137716 : CertTree := (.dual 30 [(1,p 0x2a520e548314398834518828c2),(2,p 0x2a520e44731431882c418820c2),(2,p 0x29081e318a1c318818c2),(1,p 0x318c)] [])
theorem t137716_ok : checkTreeNode 11 72 11 [4,1,0,8,7,0,2,0,3,6] [10] [] t137716 = true := by
  decide +kernel
def t137715 : CertTree := (.branch false t172728 [(2,t172729),(4,t172730),(7,t172731)])
theorem t137715_ok : checkTreeNode 11 72 11 [4,1,0,7,0,8,2,0,3,6] [] [] t137715 = true := by
  dsimp only [t137715, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t172728_ok,t172729_ok,t172730_ok,t172731_ok]
  decide +kernel
def t137714 : CertTree := (.conflictDup 3 5 6 9)
theorem t137714_ok : checkTreeNode 11 72 11 [4,1,0,7,8,0,2,10,3,6] [] [] t137714 = true := by
  decide +kernel
def t137713 : CertTree := (.branch false t172725 [(2,t172726),(7,t172727)])
theorem t137713_ok : checkTreeNode 11 72 11 [4,1,0,7,8,10,2,0,3,6] [] [] t137713 = true := by
  dsimp only [t137713, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t172725_ok,t172726_ok,t172727_ok]
  decide +kernel
def t137712 : CertTree := (.conflictDup 0 3 3 5)
theorem t137712_ok : checkTreeNode 11 72 11 [4,1,10,7,8,0,2,0,3,6] [] [] t137712 = true := by
  decide +kernel
def t137711 : CertTree := (.dual 30 [(1,p 0x2a520e548314398834518828c2),(2,p 0x2a520e44731431882c418820c2),(2,p 0x29081e318a1c318818c2),(1,p 0x318c)] [])
theorem t137711_ok : checkTreeNode 11 72 11 [4,1,0,7,8,0,2,0,3,6] [10] [] t137711 = true := by
  decide +kernel
def t137710 : CertTree := (.branch false t172721 [(2,t172722),(3,t172723),(7,t172724)])
theorem t137710_ok : checkTreeNode 11 72 11 [4,1,0,0,9,6,2,0,3,7] [] [] t137710 = true := by
  dsimp only [t137710, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t172721_ok,t172722_ok,t172723_ok,t172724_ok]
  decide +kernel
def t137709 : CertTree := (.branch false t172717 [(2,t172718),(4,t172719),(7,t172720)])
theorem t137709_ok : checkTreeNode 11 72 11 [4,1,0,9,0,6,2,0,3,7] [] [] t137709 = true := by
  dsimp only [t137709, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t172717_ok,t172718_ok,t172719_ok,t172720_ok]
  decide +kernel
def t137708 : CertTree := (.advance 5 7 t172716)
theorem t137708_ok : checkTreeNode 11 72 11 [4,1,0,8,6,9,2,0,3,7] [] [] t137708 = true := by
  dsimp only [t137708, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t172716_ok]
  decide +kernel
def t137707 : CertTree := (.branch false t172712 [(3,t172713),(5,t172714),(7,t172715)])
theorem t137707_ok : checkTreeNode 11 72 11 [4,1,8,0,6,0,2,0,3,7] [] [] t137707 = true := by
  dsimp only [t137707, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t172712_ok,t172713_ok,t172714_ok,t172715_ok]
  decide +kernel
def t137706 : CertTree := (.advance 5 7 t172711)
theorem t137706_ok : checkTreeNode 11 72 11 [4,1,0,6,8,9,2,0,3,7] [] [] t137706 = true := by
  dsimp only [t137706, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t172711_ok]
  decide +kernel
def t98913 : CertTree := (.dual 3 [(1,p 0x78c628b1c318818c2)] [])
theorem t98913_ok : checkTreeNode 11 72 10 [6,1,0,0,4,0,2,9,3,5] [] [] t98913 = true := by
  decide +kernel
def t98912 : CertTree := (.branch false t137727 [(2,t137728),(3,t137729),(7,t137730)])
theorem t98912_ok : checkTreeNode 11 72 10 [6,1,0,0,4,9,2,0,3,5] [] [] t98912 = true := by
  dsimp only [t98912, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t137727_ok,t137728_ok,t137729_ok,t137730_ok]
  decide +kernel
def t98911 : CertTree := (.branch false t137723 [(2,t137724),(5,t137725),(7,t137726)])
theorem t98911_ok : checkTreeNode 11 72 10 [6,1,0,9,4,0,2,0,3,5] [] [] t98911 = true := by
  dsimp only [t98911, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t137723_ok,t137724_ok,t137725_ok,t137726_ok]
  decide +kernel
def t98910 : CertTree := (.advance 1 3 t137722)
theorem t98910_ok : checkTreeNode 11 72 10 [6,1,9,0,4,0,2,0,3,5] [] [] t98910 = true := by
  dsimp only [t98910, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t137722_ok]
  decide +kernel
def t98909 : CertTree := (.dual 30 [(1,p 0x54a41ca90628f34518828c2),(2,p 0x54a41c88e628d2c418820c2),(2,p 0xa42078c628b1c318818c2),(1,p 0x63182108)] [])
theorem t98909_ok : checkTreeNode 11 72 10 [6,1,0,0,4,0,2,0,3,5] [9] [] t98909 = true := by
  decide +kernel
def t98908 : CertTree := (.advance 8 10 t137721)
theorem t98908_ok : checkTreeNode 11 72 10 [5,1,8,0,4,0,2,0,3,7] [] [] t98908 = true := by
  dsimp only [t98908, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t137721_ok]
  decide +kernel
def t98907 : CertTree := (.advance 5 7 t137720)
theorem t98907_ok : checkTreeNode 11 72 10 [4,1,0,0,7,8,2,0,3,6] [] [] t98907 = true := by
  dsimp only [t98907, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t137720_ok]
  decide +kernel
def t98906 : CertTree := (.branch false t137716 [(2,t137717),(5,t137718),(7,t137719)])
theorem t98906_ok : checkTreeNode 11 72 10 [4,1,0,8,7,0,2,0,3,6] [] [] t98906 = true := by
  dsimp only [t98906, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t137716_ok,t137717_ok,t137718_ok,t137719_ok]
  decide +kernel
def t98905 : CertTree := (.advance 5 7 t137715)
theorem t98905_ok : checkTreeNode 11 72 10 [4,1,0,7,0,8,2,0,3,6] [] [] t98905 = true := by
  dsimp only [t98905, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t137715_ok]
  decide +kernel
def t98904 : CertTree := (.branch false t137711 [(2,t137712),(5,t137713),(7,t137714)])
theorem t98904_ok : checkTreeNode 11 72 10 [4,1,0,7,8,0,2,0,3,6] [] [] t98904 = true := by
  dsimp only [t98904, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t137711_ok,t137712_ok,t137713_ok,t137714_ok]
  decide +kernel
def t98903 : CertTree := (.dual 30 [(1,p 0x44f34518828c2),(2,p 0x3cd2c418820c2),(2,p 0x34b1c318818c2),(1,p 0x162108)] [])
theorem t98903_ok : checkTreeNode 11 72 10 [4,1,0,0,0,6,2,9,3,7] [] [] t98903 = true := by
  decide +kernel
def t98902 : CertTree := (.advance 8 10 t137710)
theorem t98902_ok : checkTreeNode 11 72 10 [4,1,0,0,9,6,2,0,3,7] [] [] t98902 = true := by
  dsimp only [t98902, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t137710_ok]
  decide +kernel
def t98901 : CertTree := (.advance 8 10 t137709)
theorem t98901_ok : checkTreeNode 11 72 10 [4,1,0,9,0,6,2,0,3,7] [] [] t98901 = true := by
  dsimp only [t98901, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t137709_ok]
  decide +kernel
def t98900 : CertTree := (.conflictDup 1 3 8 10)
theorem t98900_ok : checkTreeNode 11 72 10 [4,1,9,0,0,6,2,0,3,7] [] [] t98900 = true := by
  decide +kernel
def t98899 : CertTree := (.dual 30 [(1,p 0x54a41c520c44f34518828c2),(2,p 0x54a41c420c3cd2c418820c2),(2,p 0x521034b1c318818c2),(1,p 0x162108)] [])
theorem t98899_ok : checkTreeNode 11 72 10 [4,1,0,0,0,6,2,0,3,7] [9] [] t98899 = true := by
  decide +kernel
def t98898 : CertTree := (.conflictDup 3 5 6 9)
theorem t98898_ok : checkTreeNode 11 72 10 [4,1,0,8,6,0,2,9,3,7] [] [] t98898 = true := by
  decide +kernel
def t98897 : CertTree := (.advance 8 10 t137708)
theorem t98897_ok : checkTreeNode 11 72 10 [4,1,0,8,6,9,2,0,3,7] [] [] t98897 = true := by
  dsimp only [t98897, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t137708_ok]
  decide +kernel
def t98896 : CertTree := (.conflictDup 1 3 8 10)
theorem t98896_ok : checkTreeNode 11 72 10 [4,1,9,8,6,0,2,0,3,7] [] [] t98896 = true := by
  decide +kernel
def t98895 : CertTree := (.dual 30 [(1,p 0x2a520e548314398834518828c2),(2,p 0x2a520e44731431882c418820c2),(2,p 0x29081e318a1c318818c2),(1,p 0x318c)] [])
theorem t98895_ok : checkTreeNode 11 72 10 [4,1,0,8,6,0,2,0,3,7] [9] [] t98895 = true := by
  decide +kernel
def t98894 : CertTree := (.advance 8 10 t137707)
theorem t98894_ok : checkTreeNode 11 72 10 [4,1,8,0,6,0,2,0,3,7] [] [] t98894 = true := by
  dsimp only [t98894, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t137707_ok]
  decide +kernel
def t98893 : CertTree := (.conflictDup 3 5 6 9)
theorem t98893_ok : checkTreeNode 11 72 10 [4,1,0,6,8,0,2,9,3,7] [] [] t98893 = true := by
  decide +kernel
def t98892 : CertTree := (.advance 8 10 t137706)
theorem t98892_ok : checkTreeNode 11 72 10 [4,1,0,6,8,9,2,0,3,7] [] [] t98892 = true := by
  dsimp only [t98892, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t137706_ok]
  decide +kernel
def t98891 : CertTree := (.conflictDup 1 3 8 10)
theorem t98891_ok : checkTreeNode 11 72 10 [4,1,9,6,8,0,2,0,3,7] [] [] t98891 = true := by
  decide +kernel
def t98890 : CertTree := (.dual 30 [(1,p 0x2a520e548314398834518828c2),(2,p 0x2a520e44731431882c418820c2),(2,p 0x29081e318a1c318818c2),(1,p 0x318c)] [])
theorem t98890_ok : checkTreeNode 11 72 10 [4,1,0,6,8,0,2,0,3,7] [9] [] t98890 = true := by
  decide +kernel
def t60859 : CertTree := (.branch false t98909 [(2,t98910),(3,t98911),(5,t98912),(7,t98913)])
theorem t60859_ok : checkTreeNode 11 72 9 [6,1,0,0,4,0,2,0,3,5] [] [] t60859 = true := by
  dsimp only [t60859, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t98909_ok,t98910_ok,t98911_ok,t98912_ok,t98913_ok]
  decide +kernel
def t60858 : CertTree := (.conflictDup 6 8 8 10)
theorem t60858_ok : checkTreeNode 11 72 9 [5,1,0,0,4,0,2,8,3,7] [] [] t60858 = true := by
  decide +kernel
def t60857 : CertTree := (.conflictDup 5 7 8 10)
theorem t60857_ok : checkTreeNode 11 72 9 [5,1,0,0,4,8,2,0,3,7] [] [] t60857 = true := by
  decide +kernel
def t60856 : CertTree := (.dual 9 [(1,p 0x2a520e4c831439882c518828c2)] [])
theorem t60856_ok : checkTreeNode 11 72 9 [5,1,0,8,4,0,2,0,3,7] [] [] t60856 = true := by
  decide +kernel
def t60855 : CertTree := (.advance 1 3 t98908)
theorem t60855_ok : checkTreeNode 11 72 9 [5,1,8,0,4,0,2,0,3,7] [] [] t60855 = true := by
  dsimp only [t60855, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t98908_ok]
  decide +kernel
def t60854 : CertTree := (.dual 30 [(1,p 0x54a41ca90628f34518828c2),(2,p 0x54a41c88e628d2c418820c2),(2,p 0xa42078c628b1c318818c2),(1,p 0x63182108)] [])
theorem t60854_ok : checkTreeNode 11 72 9 [5,1,0,0,4,0,2,0,3,7] [8] [] t60854 = true := by
  decide +kernel
def t60853 : CertTree := (.dual 3 [(1,p 0x78c628b1c318818c2)] [])
theorem t60853_ok : checkTreeNode 11 72 9 [4,1,0,0,7,0,2,8,3,6] [] [] t60853 = true := by
  decide +kernel
def t60852 : CertTree := (.advance 8 10 t98907)
theorem t60852_ok : checkTreeNode 11 72 9 [4,1,0,0,7,8,2,0,3,6] [] [] t60852 = true := by
  dsimp only [t60852, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t98907_ok]
  decide +kernel
def t60851 : CertTree := (.advance 8 10 t98906)
theorem t60851_ok : checkTreeNode 11 72 9 [4,1,0,8,7,0,2,0,3,6] [] [] t60851 = true := by
  dsimp only [t60851, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t98906_ok]
  decide +kernel
def t60850 : CertTree := (.conflictDup 1 3 8 10)
theorem t60850_ok : checkTreeNode 11 72 9 [4,1,8,0,7,0,2,0,3,6] [] [] t60850 = true := by
  decide +kernel
def t60849 : CertTree := (.dual 30 [(1,p 0x54a41ca90628f34518828c2),(2,p 0x54a41c88e628d2c418820c2),(2,p 0xa42078c628b1c318818c2),(1,p 0x63182108)] [])
theorem t60849_ok : checkTreeNode 11 72 9 [4,1,0,0,7,0,2,0,3,6] [8] [] t60849 = true := by
  decide +kernel
def t60848 : CertTree := (.dual 10000 [(1111,p 0x89a294824418820c2),(1111,p 0x69629481c318818c2),(4445,p 0x1a294a)] [])
theorem t60848_ok : checkTreeNode 11 72 9 [4,1,0,7,0,0,2,8,3,6] [] [] t60848 = true := by
  decide +kernel
def t60847 : CertTree := (.advance 8 10 t98905)
theorem t60847_ok : checkTreeNode 11 72 9 [4,1,0,7,0,8,2,0,3,6] [] [] t60847 = true := by
  dsimp only [t60847, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t98905_ok]
  decide +kernel
def t60846 : CertTree := (.advance 8 10 t98904)
theorem t60846_ok : checkTreeNode 11 72 9 [4,1,0,7,8,0,2,0,3,6] [] [] t60846 = true := by
  dsimp only [t60846, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t98904_ok]
  decide +kernel
def t60845 : CertTree := (.conflictDup 1 3 8 10)
theorem t60845_ok : checkTreeNode 11 72 9 [4,1,8,7,0,0,2,0,3,6] [] [] t60845 = true := by
  decide +kernel
def t60844 : CertTree := (.dual 30 [(1,p 0x54a41caa2394834518828c2),(2,p 0x54a41c89e31482c418820c2),(2,p 0xa42079a29481c318818c2),(1,p 0x1a294a)] [])
theorem t60844_ok : checkTreeNode 11 72 9 [4,1,0,7,0,0,2,0,3,6] [8] [] t60844 = true := by
  decide +kernel
def t60843 : CertTree := (.branch false t98899 [(2,t98900),(3,t98901),(4,t98902),(7,t98903)])
theorem t60843_ok : checkTreeNode 11 72 9 [4,1,0,0,0,6,2,0,3,7] [] [] t60843 = true := by
  dsimp only [t60843, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t98899_ok,t98900_ok,t98901_ok,t98902_ok,t98903_ok]
  decide +kernel
def t60842 : CertTree := (.conflictDup 6 8 8 10)
theorem t60842_ok : checkTreeNode 11 72 9 [4,1,0,0,6,0,2,8,3,7] [] [] t60842 = true := by
  decide +kernel
def t60841 : CertTree := (.conflictDup 5 7 8 10)
theorem t60841_ok : checkTreeNode 11 72 9 [4,1,0,0,6,8,2,0,3,7] [] [] t60841 = true := by
  decide +kernel
def t60840 : CertTree := (.branch false t98895 [(2,t98896),(5,t98897),(7,t98898)])
theorem t60840_ok : checkTreeNode 11 72 9 [4,1,0,8,6,0,2,0,3,7] [] [] t60840 = true := by
  dsimp only [t60840, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t98895_ok,t98896_ok,t98897_ok,t98898_ok]
  decide +kernel
def t60839 : CertTree := (.advance 1 3 t98894)
theorem t60839_ok : checkTreeNode 11 72 9 [4,1,8,0,6,0,2,0,3,7] [] [] t60839 = true := by
  dsimp only [t60839, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t98894_ok]
  decide +kernel
def t60838 : CertTree := (.dual 30 [(1,p 0x54a41ca90628f34518828c2),(2,p 0x54a41c88e628d2c418820c2),(2,p 0xa42078c628b1c318818c2),(1,p 0x63182108)] [])
theorem t60838_ok : checkTreeNode 11 72 9 [4,1,0,0,6,0,2,0,3,7] [8] [] t60838 = true := by
  decide +kernel
def t60837 : CertTree := (.conflictDup 6 8 8 10)
theorem t60837_ok : checkTreeNode 11 72 9 [4,1,0,6,0,0,2,8,3,7] [] [] t60837 = true := by
  decide +kernel
def t60836 : CertTree := (.conflictDup 5 7 8 10)
theorem t60836_ok : checkTreeNode 11 72 9 [4,1,0,6,0,8,2,0,3,7] [] [] t60836 = true := by
  decide +kernel
def t60835 : CertTree := (.branch false t98890 [(2,t98891),(5,t98892),(7,t98893)])
theorem t60835_ok : checkTreeNode 11 72 9 [4,1,0,6,8,0,2,0,3,7] [] [] t60835 = true := by
  dsimp only [t60835, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t98890_ok,t98891_ok,t98892_ok,t98893_ok]
  decide +kernel
def t60834 : CertTree := (.dual 2 [(1,p 0x1121071e294a),(1,p 0x294a)] [])
theorem t60834_ok : checkTreeNode 11 72 9 [4,1,8,6,0,0,2,0,3,7] [] [] t60834 = true := by
  decide +kernel
def t60833 : CertTree := (.dual 30 [(1,p 0x54a41caa2394834518828c2),(2,p 0x54a41c89e31482c418820c2),(2,p 0xa42079a29481c318818c2),(1,p 0x1a294a)] [])
theorem t60833_ok : checkTreeNode 11 72 9 [4,1,0,6,0,0,2,0,3,7] [8] [] t60833 = true := by
  decide +kernel
def t31074 : CertTree := (.advance 8 10 t60859)
theorem t31074_ok : checkTreeNode 11 72 8 [6,1,0,0,4,0,2,0,3,5] [] [] t31074 = true := by
  dsimp only [t31074, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t60859_ok]
  decide +kernel
def t31073 : CertTree := (.branch false t60854 [(2,t60855),(3,t60856),(5,t60857),(7,t60858)])
theorem t31073_ok : checkTreeNode 11 72 8 [5,1,0,0,4,0,2,0,3,7] [] [] t31073 = true := by
  dsimp only [t31073, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t60854_ok,t60855_ok,t60856_ok,t60857_ok,t60858_ok]
  decide +kernel
def t31072 : CertTree := (.dual 30 [(1,p 0x15294914a40a51ca90628f34518828c2),(2,p 0x15294914a40a51c88e628d2c418820c2),(2,p 0xa94a48a52078c628b1c318818c2),(1,p 0xa94a4863182108),(9,p 0x5294)] [])
theorem t31072_ok : checkTreeNode 11 72 8 [5,1,0,0,4,0,2,7,3,0] [] [] t31072 = true := by
  decide +kernel
def t31071 : CertTree := (.dual 10006 [(233,p 0x1529492a520e29061482913c718838c2),(465,p 0x1529492a520e250610828f2c518820c2),(930,p 0x54a524990838b1c318818c2)] [])
theorem t31071_ok : checkTreeNode 11 72 8 [5,1,0,0,4,7,2,0,3,0] [] [] t31071 = true := by
  decide +kernel
def t31070 : CertTree := (.dual 10000 [(741,p 0x1529492a520e4c931439882c518828c2),(370,p 0x1529492a520e44731439882c518828c2)] [])
theorem t31070_ok : checkTreeNode 11 72 8 [5,1,0,7,4,0,2,0,3,0] [] [] t31070 = true := by
  decide +kernel
def t31069 : CertTree := (.dual 4 [(1,p 0xa94a49325071e398a2c420c2104),(2,p 0x5294)] [])
theorem t31069_ok : checkTreeNode 11 72 8 [5,1,7,0,4,0,2,0,3,0] [] [] t31069 = true := by
  decide +kernel
def t31068 : CertTree := (.dual 30 [(1,p 0x2a529254a41ca90628f34518828c2),(2,p 0x2a529254a41c88e628d2c418820c2),(2,p 0xa94a48a42078c628b1c318818c2),(1,p 0xa94a4863182108),(9,p 0x5294)] [])
theorem t31068_ok : checkTreeNode 11 72 8 [5,1,0,0,4,0,2,0,3,0] [7] [] t31068 = true := by
  decide +kernel
def t31067 : CertTree := (.conflictDup 6 8 8 10)
theorem t31067_ok : checkTreeNode 11 72 8 [4,1,0,0,0,0,2,7,3,6] [] [] t31067 = true := by
  decide +kernel
def t31066 : CertTree := (.conflictDup 5 7 8 10)
theorem t31066_ok : checkTreeNode 11 72 8 [4,1,0,0,0,7,2,0,3,6] [] [] t31066 = true := by
  decide +kernel
def t31065 : CertTree := (.branch false t60849 [(2,t60850),(3,t60851),(5,t60852),(7,t60853)])
theorem t31065_ok : checkTreeNode 11 72 8 [4,1,0,0,7,0,2,0,3,6] [] [] t31065 = true := by
  dsimp only [t31065, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t60849_ok,t60850_ok,t60851_ok,t60852_ok,t60853_ok]
  decide +kernel
def t31064 : CertTree := (.branch false t60844 [(2,t60845),(4,t60846),(5,t60847),(7,t60848)])
theorem t31064_ok : checkTreeNode 11 72 8 [4,1,0,7,0,0,2,0,3,6] [] [] t31064 = true := by
  dsimp only [t31064, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t60844_ok,t60845_ok,t60846_ok,t60847_ok,t60848_ok]
  decide +kernel
def t31063 : CertTree := (.dual 10 [(1,p 0x54a41c79e58841842082102),(1,p 0x4c941c7962108),(4,p 0x6962108),(1,p 0x294a)] [])
theorem t31063_ok : checkTreeNode 11 72 8 [4,1,7,0,0,0,2,0,3,6] [] [] t31063 = true := by
  decide +kernel
def t31062 : CertTree := (.dual 30 [(1,p 0xa94839544f34518828c2),(2,p 0xa9483913cd2c418820c2),(2,p 0x14840f34b1c318818c2),(1,p 0x6962108)] [])
theorem t31062_ok : checkTreeNode 11 72 8 [4,1,0,0,0,0,2,0,3,6] [7] [] t31062 = true := by
  decide +kernel
def t31061 : CertTree := (.advance 5 7 t60843)
theorem t31061_ok : checkTreeNode 11 72 8 [4,1,0,0,0,6,2,0,3,7] [] [] t31061 = true := by
  dsimp only [t31061, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t60843_ok]
  decide +kernel
def t31060 : CertTree := (.dual 30 [(1,p 0x15294914a40a51c528c44f34518828c2),(2,p 0xa94a48a520528e3cd2c418820c2),(2,p 0x54a524529034b1c318818c2),(1,p 0x152949162108),(9,p 0x5294)] [])
theorem t31060_ok : checkTreeNode 11 72 8 [4,1,0,0,0,6,2,7,3,0] [] [] t31060 = true := by
  decide +kernel
def t31059 : CertTree := (.dual 10006 [(233,p 0x1529492a520e29061482913c718838c2),(465,p 0x1529492a520e250610828f2c518820c2),(930,p 0x54a524990838b1c318818c2)] [])
theorem t31059_ok : checkTreeNode 11 72 8 [4,1,0,0,7,6,2,0,3,0] [] [] t31059 = true := by
  decide +kernel
def t31058 : CertTree := (.dual 8 [(1,p 0x1529492a520e25061e39482c518820c2)] [])
theorem t31058_ok : checkTreeNode 11 72 8 [4,1,0,7,0,6,2,0,3,0] [] [] t31058 = true := by
  decide +kernel
def t31057 : CertTree := (.conflictDup 1 3 5 7)
theorem t31057_ok : checkTreeNode 11 72 8 [4,1,7,0,0,6,2,0,3,0] [] [] t31057 = true := by
  decide +kernel
def t31056 : CertTree := (.dual 30 [(1,p 0x2a529254a41c520c44f34518828c2),(2,p 0x2a529254a41c420c3cd2c418820c2),(2,p 0x54a524521034b1c318818c2),(1,p 0x152949162108),(9,p 0x5294)] [])
theorem t31056_ok : checkTreeNode 11 72 8 [4,1,0,0,0,6,2,0,3,0] [7] [] t31056 = true := by
  decide +kernel
def t31055 : CertTree := (.branch false t60838 [(2,t60839),(3,t60840),(5,t60841),(7,t60842)])
theorem t31055_ok : checkTreeNode 11 72 8 [4,1,0,0,6,0,2,0,3,7] [] [] t31055 = true := by
  dsimp only [t31055, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t60838_ok,t60839_ok,t60840_ok,t60841_ok,t60842_ok]
  decide +kernel
def t31054 : CertTree := (.dual 30 [(1,p 0x15294914a40a51ca90628f34518828c2),(2,p 0x15294914a40a51c88e628d2c418820c2),(2,p 0xa94a48a52078c628b1c318818c2),(1,p 0xa94a4863182108),(9,p 0x5294)] [])
theorem t31054_ok : checkTreeNode 11 72 8 [4,1,0,0,6,0,2,7,3,0] [] [] t31054 = true := by
  decide +kernel
def t31053 : CertTree := (.dual 10006 [(233,p 0x1529492a520e29061482913c718838c2),(465,p 0x1529492a520e250610828f2c518820c2),(930,p 0x54a524990838b1c318818c2)] [])
theorem t31053_ok : checkTreeNode 11 72 8 [4,1,0,0,6,7,2,0,3,0] [] [] t31053 = true := by
  decide +kernel
def t31052 : CertTree := (.dual 10000 [(741,p 0x1529492a520e4c931439882c518828c2),(370,p 0x1529492a520e44731439882c518828c2)] [])
theorem t31052_ok : checkTreeNode 11 72 8 [4,1,0,7,6,0,2,0,3,0] [] [] t31052 = true := by
  decide +kernel
def t31051 : CertTree := (.dual 4 [(1,p 0xa94a49325071e398a2c420c2104),(2,p 0x5294)] [])
theorem t31051_ok : checkTreeNode 11 72 8 [4,1,7,0,6,0,2,0,3,0] [] [] t31051 = true := by
  decide +kernel
def t31050 : CertTree := (.dual 30 [(1,p 0x2a529254a41ca90628f34518828c2),(2,p 0x2a529254a41c88e628d2c418820c2),(2,p 0xa94a48a42078c628b1c318818c2),(1,p 0xa94a4863182108),(9,p 0x5294)] [])
theorem t31050_ok : checkTreeNode 11 72 8 [4,1,0,0,6,0,2,0,3,0] [7] [] t31050 = true := by
  decide +kernel
def t31049 : CertTree := (.branch false t60833 [(2,t60834),(4,t60835),(5,t60836),(7,t60837)])
theorem t31049_ok : checkTreeNode 11 72 8 [4,1,0,6,0,0,2,0,3,7] [] [] t31049 = true := by
  dsimp only [t31049, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t60833_ok,t60834_ok,t60835_ok,t60836_ok,t60837_ok]
  decide +kernel
def t31048 : CertTree := (.dual 30 [(1,p 0x15294914a40a51caa2394834518828c2),(2,p 0x15294914a40a51c89e31482c418820c2),(2,p 0xa94a48a52079a29481c318818c2),(1,p 0x1529491a294a),(9,p 0x5294)] [])
theorem t31048_ok : checkTreeNode 11 72 8 [4,1,0,6,0,0,2,7,3,0] [] [] t31048 = true := by
  decide +kernel
def t31047 : CertTree := (.dual 8 [(1,p 0x1529492a520e25061e39482c518820c2)] [])
theorem t31047_ok : checkTreeNode 11 72 8 [4,1,0,6,0,7,2,0,3,0] [] [] t31047 = true := by
  decide +kernel
def t31046 : CertTree := (.dual 10000 [(741,p 0x1529492a520e4c931439882c518828c2),(370,p 0x1529492a520e44731439882c518828c2)] [])
theorem t31046_ok : checkTreeNode 11 72 8 [4,1,0,6,7,0,2,0,3,0] [] [] t31046 = true := by
  decide +kernel
def t31045 : CertTree := (.dual 30 [(1,p 0x1529492a520e5511ca40c51852882942),(2,p 0x54a524a9483913c62902946),(2,p 0xa94a48a42079a2948),(1,p 0x1529491a294a),(9,p 0x5294)] [])
theorem t31045_ok : checkTreeNode 11 72 8 [4,1,7,6,0,0,2,0,3,0] [] [] t31045 = true := by
  decide +kernel
def t31044 : CertTree := (.dual 30 [(1,p 0x2a529254a41caa2394834518828c2),(2,p 0x2a529254a41c89e31482c418820c2),(2,p 0xa94a48a42079a29481c318818c2),(1,p 0x1529491a294a),(9,p 0x5294)] [])
theorem t31044_ok : checkTreeNode 11 72 8 [4,1,0,6,0,0,2,0,3,0] [7] [] t31044 = true := by
  decide +kernel
def t12982 : CertTree := (.conflictDup 6 8 8 10)
theorem t12982_ok : checkTreeNode 11 72 7 [0,1,0,0,4,0,2,6,3,5] [] [] t12982 = true := by
  decide +kernel
def t12981 : CertTree := (.conflictDup 5 7 8 10)
theorem t12981_ok : checkTreeNode 11 72 7 [0,1,0,0,4,6,2,0,3,5] [] [] t12981 = true := by
  decide +kernel
def t12980 : CertTree := (.dual 9999 [(667,p 0x54a41c98e628731058a3109),(666,p 0x54a41c88e62873105883109),(4667,p 0x3)] [])
theorem t12980_ok : checkTreeNode 11 72 7 [0,1,0,6,4,0,2,0,3,5] [] [] t12980 = true := by
  decide +kernel
def t12979 : CertTree := (.dual 10001 [(86,p 0x54a41ca94628f1c830e410b),(173,p 0x54a41c88e628b14830a4107),(1293,p 0x54a41c78e628b14830a4107),(2586,p 0xc6305)] [])
theorem t12979_ok : checkTreeNode 11 72 7 [0,1,6,0,4,0,2,0,3,5] [] [] t12979 = true := by
  decide +kernel
def t12978 : CertTree := (.advance 0 2 t31074)
theorem t12978_ok : checkTreeNode 11 72 7 [6,1,0,0,4,0,2,0,3,5] [] [] t12978 = true := by
  dsimp only [t12978, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t31074_ok]
  decide +kernel
def t12977 : CertTree := (.dual 30 [(1,p 0xa94839520c51e68a310b),(2,p 0xa9483911cc51a5883109),(2,p 0x14840f18c5163863107),(1,p 0x18c6084205),(9,p 0x3)] [])
theorem t12977_ok : checkTreeNode 11 72 7 [0,1,0,0,4,0,2,0,3,5] [6] [] t12977 = true := by
  decide +kernel
def t12976 : CertTree := (.branch false t31068 [(2,t31069),(3,t31070),(5,t31071),(7,t31072),(9,t31073)])
theorem t12976_ok : checkTreeNode 11 72 7 [5,1,0,0,4,0,2,0,3,0] [] [] t12976 = true := by
  dsimp only [t12976, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t31068_ok,t31069_ok,t31070_ok,t31071_ok,t31072_ok,t31073_ok]
  decide +kernel
def t12975 : CertTree := (.branch false t31062 [(2,t31063),(3,t31064),(4,t31065),(5,t31066),(7,t31067)])
theorem t12975_ok : checkTreeNode 11 72 7 [4,1,0,0,0,0,2,0,3,6] [] [] t12975 = true := by
  dsimp only [t12975, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t31062_ok,t31063_ok,t31064_ok,t31065_ok,t31066_ok,t31067_ok]
  decide +kernel
def t12974 : CertTree := (.dual 10000 [(833,p 0x2a5292294814a3933cd24418820c2),(834,p 0x15294914a40f34b1c318818c2),(833,p 0x15294914a40f2cb1c318818c2),(1667,p 0x294a162108)] [])
theorem t12974_ok : checkTreeNode 11 72 7 [4,1,0,0,0,0,2,6,3,0] [] [] t12974 = true := by
  decide +kernel
def t12973 : CertTree := (.branch false t31056 [(2,t31057),(3,t31058),(4,t31059),(7,t31060),(9,t31061)])
theorem t12973_ok : checkTreeNode 11 72 7 [4,1,0,0,0,6,2,0,3,0] [] [] t12973 = true := by
  dsimp only [t12973, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t31056_ok,t31057_ok,t31058_ok,t31059_ok,t31060_ok,t31061_ok]
  decide +kernel
def t12972 : CertTree := (.branch false t31050 [(2,t31051),(3,t31052),(5,t31053),(7,t31054),(9,t31055)])
theorem t12972_ok : checkTreeNode 11 72 7 [4,1,0,0,6,0,2,0,3,0] [] [] t12972 = true := by
  dsimp only [t12972, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t31050_ok,t31051_ok,t31052_ok,t31053_ok,t31054_ok,t31055_ok]
  decide +kernel
def t12971 : CertTree := (.branch false t31044 [(2,t31045),(4,t31046),(5,t31047),(7,t31048),(9,t31049)])
theorem t12971_ok : checkTreeNode 11 72 7 [4,1,0,6,0,0,2,0,3,0] [] [] t12971 = true := by
  dsimp only [t12971, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t31044_ok,t31045_ok,t31046_ok,t31047_ok,t31048_ok,t31049_ok]
  decide +kernel
def t12970 : CertTree := (.dual 4 [(1,p 0x152949264a0e3cf2c420c2104),(2,p 0x5294)] [])
theorem t12970_ok : checkTreeNode 11 72 7 [4,1,6,0,0,0,2,0,3,0] [] [] t12970 = true := by
  decide +kernel
def t12969 : CertTree := (.dual 30 [(1,p 0x54a524a94839544f34518828c2),(2,p 0x54a524a9483913cd2c418820c2),(2,p 0x15294914840f34b1c318818c2),(1,p 0x54a5246962108),(9,p 0x5294)] [])
theorem t12969_ok : checkTreeNode 11 72 7 [4,1,0,0,0,0,2,0,3,0] [6] [] t12969 = true := by
  decide +kernel
def t4152 : CertTree := (.branch false t12977 [(0,t12978),(2,t12979),(3,t12980),(5,t12981),(7,t12982)])
theorem t4152_ok : checkTreeNode 11 72 6 [0,1,0,0,4,0,2,0,3,5] [] [] t4152 = true := by
  dsimp only [t4152, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t12977_ok,t12978_ok,t12979_ok,t12980_ok,t12981_ok,t12982_ok]
  decide +kernel
def t4151 : CertTree := (.dual 30 [(1,p 0x2a5292294814a39520c51e68a310b),(2,p 0x2a5292294814a3911cc51a5883109),(2,p 0x15294914a40f18c5163863107),(1,p 0x2a529218c6084205),(9,p 0x14a503)] [])
theorem t4151_ok : checkTreeNode 11 72 6 [0,1,0,0,4,0,2,5,3,0] [] [] t4151 = true := by
  decide +kernel
def t4150 : CertTree := (.dual 9999 [(571,p 0x2a529254a41c520c29051e68c310d),(858,p 0x2a529229081a3863107),(285,p 0xa94a4884203863105),(286,p 0x294a108405),(2857,p 0x14a503)] [])
theorem t4150_ok : checkTreeNode 11 72 6 [0,1,0,0,4,5,2,0,3,0] [] [] t4150 = true := by
  decide +kernel
def t4149 : CertTree := (.dual 9999 [(667,p 0x2a529254a41c98e628731058a3109),(666,p 0x2a529254a41c88e62873105883109),(4667,p 0x14a503)] [])
theorem t4149_ok : checkTreeNode 11 72 6 [0,1,0,5,4,0,2,0,3,0] [] [] t4149 = true := by
  decide +kernel
def t4148 : CertTree := (.dual 10000 [(769,p 0x2a529254a41c992628f18830a410b),(385,p 0x1529492a520e3c731458a4187),(5000,p 0x14a503)] [])
theorem t4148_ok : checkTreeNode 11 72 6 [0,1,5,0,4,0,2,0,3,0] [] [] t4148 = true := by
  decide +kernel
def t4147 : CertTree := (.advance 0 2 t12976)
theorem t4147_ok : checkTreeNode 11 72 6 [5,1,0,0,4,0,2,0,3,0] [] [] t4147 = true := by
  dsimp only [t4147, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t12976_ok]
  decide +kernel
def t4146 : CertTree := (.dual 30 [(1,p 0x54a524a94839520c51e68a310b),(2,p 0x54a524a9483911cc51a5883109),(2,p 0x15294914840f18c5163863107),(1,p 0x2a529218c6084205),(9,p 0x14a503)] [])
theorem t4146_ok : checkTreeNode 11 72 6 [0,1,0,0,4,0,2,0,3,0] [5] [] t4146 = true := by
  decide +kernel
def t4145 : CertTree := (.branch false t12969 [(2,t12970),(3,t12971),(4,t12972),(5,t12973),(7,t12974),(9,t12975)])
theorem t4145_ok : checkTreeNode 11 72 6 [4,1,0,0,0,0,2,0,3,0] [] [] t4145 = true := by
  dsimp only [t4145, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t12969_ok,t12970_ok,t12971_ok,t12972_ok,t12973_ok,t12974_ok,t12975_ok]
  decide +kernel
def t1002 : CertTree := (.dual 30 [(1,p 0x54a524529029472a89e68a310b),(2,p 0x54a524529029472279a5883109),(2,p 0x2a529229481e6963863107),(1,p 0x1529491a5884205),(9,p 0x14a503)] [])
theorem t1002_ok : checkTreeNode 11 72 5 [0,1,0,0,0,0,2,4,3,0] [] [] t1002 = true := by
  decide +kernel
def t1001 : CertTree := (.dual 10001 [(294,p 0x54a524a94838a41889e68c3109),(662,p 0x54a524a94838a41879e4883109),(1103,p 0xa94a4884206923863105),(441,p 0x54a5245923863105),(147,p 0x54a5245884205),(441,p 0x152949084205),(956,p 0x14a505)] [])
theorem t1001_ok : checkTreeNode 11 72 5 [0,1,0,0,0,4,2,0,3,0] [] [] t1001 = true := by
  decide +kernel
def t1000 : CertTree := (.branch false t4146 [(0,t4147),(2,t4148),(3,t4149),(5,t4150),(7,t4151),(9,t4152)])
theorem t1000_ok : checkTreeNode 11 72 5 [0,1,0,0,4,0,2,0,3,0] [] [] t1000 = true := by
  dsimp only [t1000, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t4146_ok,t4147_ok,t4148_ok,t4149_ok,t4150_ok,t4151_ok,t4152_ok]
  decide +kernel
def t999 : CertTree := (.dual 9999 [(667,p 0x54a524a9483933c729058a3109),(666,p 0x54a524a9483913c72905883109),(4667,p 0x14a503)] [])
theorem t999_ok : checkTreeNode 11 72 5 [0,1,0,4,0,0,2,0,3,0] [] [] t999 = true := by
  decide +kernel
def t998 : CertTree := (.dual 16 [(2,p 0x54a524a9483913cb14830a4107),(1,p 0x54a524890838f3c91083084107),(1,p 0x1529491e5884207),(4,p 0x14a503)] [])
theorem t998_ok : checkTreeNode 11 72 5 [0,1,4,0,0,0,2,0,3,0] [] [] t998 = true := by
  decide +kernel
def t997 : CertTree := (.advance 0 2 t4145)
theorem t997_ok : checkTreeNode 11 72 5 [4,1,0,0,0,0,2,0,3,0] [] [] t997 = true := by
  dsimp only [t997, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t4145_ok]
  decide +kernel
end Pure11L72
