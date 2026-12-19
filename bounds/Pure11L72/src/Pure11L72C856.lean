import Pure11L72C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000

namespace Pure11L72
open LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge
open LeapsInBounds.Golomb
def t227732 : CertTree := (.conflictDup 4 7 7 9)
theorem t227732_ok : checkTreeNode 11 72 16 [8,1,13,12,7,4,6,15,2,3] [] [] t227732 = true := by
  decide +kernel
def t227731 : CertTree := (.dual 30 [(1,p 0xa94838a418420a),(2,p 0x54a41c420c),(2,p 0x5210)] [])
theorem t227731_ok : checkTreeNode 11 72 16 [8,1,13,12,7,4,6,0,2,3] [15] [] t227731 = true := by
  decide +kernel
def t227730 : CertTree := (.conflictDup 3 6 7 10)
theorem t227730_ok : checkTreeNode 11 72 16 [7,1,11,6,10,4,9,15,2,3] [] [] t227730 = true := by
  decide +kernel
def t227729 : CertTree := (.dual 30 [(1,p 0xa94838a418420a),(2,p 0x54a41c420c),(2,p 0x5210)] [])
theorem t227729_ok : checkTreeNode 11 72 16 [7,1,11,6,10,4,9,0,2,3] [15] [] t227729 = true := by
  decide +kernel
def t224390 : CertTree := (.branch false t227731 [(7,t227732)])
theorem t224390_ok : checkTreeNode 11 72 15 [8,1,13,12,7,4,6,0,2,3] [] [] t224390 = true := by
  dsimp only [t224390, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t227731_ok,t227732_ok]
  decide +kernel
def t224389 : CertTree := (.conflictDup 0 3 7 10)
theorem t224389_ok : checkTreeNode 11 72 15 [7,1,11,9,13,4,6,14,2,3] [] [] t224389 = true := by
  decide +kernel
def t224388 : CertTree := (.dual 30 [(1,p 0xa94838a418420a),(2,p 0x54a41c420c),(2,p 0x5210)] [])
theorem t224388_ok : checkTreeNode 11 72 15 [7,1,11,9,13,4,6,0,2,3] [14] [] t224388 = true := by
  decide +kernel
def t224387 : CertTree := (.branch false t227729 [(7,t227730)])
theorem t224387_ok : checkTreeNode 11 72 15 [7,1,11,6,10,4,9,0,2,3] [] [] t224387 = true := by
  dsimp only [t224387, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t227729_ok,t227730_ok]
  decide +kernel
def t216722 : CertTree := (.conflictDup 3 5 6 8)
theorem t216722_ok : checkTreeNode 11 72 14 [8,1,0,12,7,4,6,13,2,3] [] [] t216722 = true := by
  decide +kernel
def t216721 : CertTree := (.advance 1 3 t224390)
theorem t216721_ok : checkTreeNode 11 72 14 [8,1,13,12,7,4,6,0,2,3] [] [] t216721 = true := by
  dsimp only [t216721, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t224390_ok]
  decide +kernel
def t216720 : CertTree := (.dual 30 [(1,p 0xa94838a418420a34518828c2),(2,p 0x54a41c420c2c418820c2),(2,p 0x52101c318818c2)] [])
theorem t216720_ok : checkTreeNode 11 72 14 [8,1,0,12,7,4,6,0,2,3] [13] [] t216720 = true := by
  decide +kernel
def t216719 : CertTree := (.conflictDup 2 4 7 10)
theorem t216719_ok : checkTreeNode 11 72 14 [8,1,11,7,0,4,6,13,2,3] [] [] t216719 = true := by
  decide +kernel
def t216718 : CertTree := (.conflictDup 0 3 3 5)
theorem t216718_ok : checkTreeNode 11 72 14 [8,1,11,7,13,4,6,0,2,3] [] [] t216718 = true := by
  decide +kernel
def t216717 : CertTree := (.dual 30 [(1,p 0x1529071483111ca40c51852882942),(2,p 0x54a41c420c3c62902946),(2,p 0x29081a2948),(1,p 0x294a)] [])
theorem t216717_ok : checkTreeNode 11 72 14 [8,1,11,7,0,4,6,0,2,3] [13] [] t216717 = true := by
  decide +kernel
def t216716 : CertTree := (.conflictDup 1 4 6 9)
theorem t216716_ok : checkTreeNode 11 72 14 [7,1,11,9,0,4,6,13,2,3] [] [] t216716 = true := by
  decide +kernel
def t216715 : CertTree := (.branch false t224388 [(7,t224389)])
theorem t216715_ok : checkTreeNode 11 72 14 [7,1,11,9,13,4,6,0,2,3] [] [] t216715 = true := by
  dsimp only [t216715, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t224388_ok,t224389_ok]
  decide +kernel
def t216714 : CertTree := (.dual 30 [(1,p 0x1529071483111ca40c51852882942),(2,p 0x54a41c420c3c62902946),(2,p 0x29081a2948),(1,p 0x294a)] [])
theorem t216714_ok : checkTreeNode 11 72 14 [7,1,11,9,0,4,6,0,2,3] [13] [] t216714 = true := by
  decide +kernel
def t216713 : CertTree := (.conflictDup 3 5 7 10)
theorem t216713_ok : checkTreeNode 11 72 14 [8,1,0,12,6,4,7,13,2,3] [] [] t216713 = true := by
  decide +kernel
def t216712 : CertTree := (.conflictDup 0 3 3 6)
theorem t216712_ok : checkTreeNode 11 72 14 [8,1,13,12,6,4,7,0,2,3] [] [] t216712 = true := by
  decide +kernel
def t216711 : CertTree := (.dual 30 [(1,p 0xa94838a418420a34518828c2),(2,p 0x54a41c420c2c418820c2),(2,p 0x52101c318818c2)] [])
theorem t216711_ok : checkTreeNode 11 72 14 [8,1,0,12,6,4,7,0,2,3] [13] [] t216711 = true := by
  decide +kernel
def t216710 : CertTree := (.advance 4 6 t224387)
theorem t216710_ok : checkTreeNode 11 72 14 [7,1,11,6,10,4,9,0,2,3] [] [] t216710 = true := by
  dsimp only [t216710, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t224387_ok]
  decide +kernel
def t200908 : CertTree := (.conflictDup 4 7 7 10)
theorem t200908_ok : checkTreeNode 11 72 13 [8,1,0,0,7,4,6,12,2,3] [] [] t200908 = true := by
  decide +kernel
def t200907 : CertTree := (.branch false t216720 [(2,t216721),(7,t216722)])
theorem t200907_ok : checkTreeNode 11 72 13 [8,1,0,12,7,4,6,0,2,3] [] [] t200907 = true := by
  dsimp only [t200907, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t216720_ok,t216721_ok,t216722_ok]
  decide +kernel
def t200906 : CertTree := (.dual 2 [(1,p 0x94202108),(1,p 0x2108)] [])
theorem t200906_ok : checkTreeNode 11 72 13 [8,1,12,0,7,4,6,0,2,3] [] [] t200906 = true := by
  decide +kernel
def t200905 : CertTree := (.dual 30 [(1,p 0x2a520e290610828f34518828c2),(2,p 0x15290710830d2c418820c2),(2,p 0x14840b1c318818c2),(1,p 0x2108)] [])
theorem t200905_ok : checkTreeNode 11 72 13 [8,1,0,0,7,4,6,0,2,3] [12] [] t200905 = true := by
  decide +kernel
def t200904 : CertTree := (.conflictDup 3 5 6 8)
theorem t200904_ok : checkTreeNode 11 72 13 [8,1,0,7,11,4,6,12,2,3] [] [] t200904 = true := by
  decide +kernel
def t200903 : CertTree := (.conflictDup 0 3 4 7)
theorem t200903_ok : checkTreeNode 11 72 13 [8,1,12,7,11,4,6,0,2,3] [] [] t200903 = true := by
  decide +kernel
def t200902 : CertTree := (.dual 30 [(1,p 0xa94838a418420a34518828c2),(2,p 0x54a41c420c2c418820c2),(2,p 0x52101c318818c2)] [])
theorem t200902_ok : checkTreeNode 11 72 13 [8,1,0,7,11,4,6,0,2,3] [12] [] t200902 = true := by
  decide +kernel
def t200901 : CertTree := (.branch false t216717 [(4,t216718),(7,t216719)])
theorem t200901_ok : checkTreeNode 11 72 13 [8,1,11,7,0,4,6,0,2,3] [] [] t200901 = true := by
  dsimp only [t200901, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t216717_ok,t216718_ok,t216719_ok]
  decide +kernel
def t200900 : CertTree := (.conflictDup 3 5 6 9)
theorem t200900_ok : checkTreeNode 11 72 13 [7,1,0,11,9,4,6,12,2,3] [] [] t200900 = true := by
  decide +kernel
def t200899 : CertTree := (.conflictDup 1 3 4 6)
theorem t200899_ok : checkTreeNode 11 72 13 [7,1,12,11,9,4,6,0,2,3] [] [] t200899 = true := by
  decide +kernel
def t200898 : CertTree := (.dual 30 [(1,p 0xa94838a418420a34518828c2),(2,p 0x54a41c420c2c418820c2),(2,p 0x52101c318818c2)] [])
theorem t200898_ok : checkTreeNode 11 72 13 [7,1,0,11,9,4,6,0,2,3] [12] [] t200898 = true := by
  decide +kernel
def t200897 : CertTree := (.conflictDup 3 5 6 9)
theorem t200897_ok : checkTreeNode 11 72 13 [7,1,0,9,11,4,6,12,2,3] [] [] t200897 = true := by
  decide +kernel
def t200896 : CertTree := (.conflictDup 2 4 4 7)
theorem t200896_ok : checkTreeNode 11 72 13 [7,1,12,9,11,4,6,0,2,3] [] [] t200896 = true := by
  decide +kernel
def t200895 : CertTree := (.dual 30 [(1,p 0xa94838a418420a34518828c2),(2,p 0x54a41c420c2c418820c2),(2,p 0x52101c318818c2)] [])
theorem t200895_ok : checkTreeNode 11 72 13 [7,1,0,9,11,4,6,0,2,3] [12] [] t200895 = true := by
  decide +kernel
def t200894 : CertTree := (.branch false t216714 [(4,t216715),(7,t216716)])
theorem t200894_ok : checkTreeNode 11 72 13 [7,1,11,9,0,4,6,0,2,3] [] [] t200894 = true := by
  dsimp only [t200894, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t216714_ok,t216715_ok,t216716_ok]
  decide +kernel
def t200893 : CertTree := (.conflictDup 4 7 7 10)
theorem t200893_ok : checkTreeNode 11 72 13 [8,1,0,0,6,4,7,12,2,3] [] [] t200893 = true := by
  decide +kernel
def t200892 : CertTree := (.branch false t216711 [(2,t216712),(7,t216713)])
theorem t200892_ok : checkTreeNode 11 72 13 [8,1,0,12,6,4,7,0,2,3] [] [] t200892 = true := by
  dsimp only [t200892, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t216711_ok,t216712_ok,t216713_ok]
  decide +kernel
def t200891 : CertTree := (.dual 2 [(1,p 0x94202108),(1,p 0x2108)] [])
theorem t200891_ok : checkTreeNode 11 72 13 [8,1,12,0,6,4,7,0,2,3] [] [] t200891 = true := by
  decide +kernel
def t200890 : CertTree := (.dual 30 [(1,p 0x2a520e290610828f34518828c2),(2,p 0x15290710830d2c418820c2),(2,p 0x14840b1c318818c2),(1,p 0x2108)] [])
theorem t200890_ok : checkTreeNode 11 72 13 [8,1,0,0,6,4,7,0,2,3] [12] [] t200890 = true := by
  decide +kernel
def t200889 : CertTree := (.conflictDup 3 6 7 10)
theorem t200889_ok : checkTreeNode 11 72 13 [8,1,0,7,6,4,11,12,2,3] [] [] t200889 = true := by
  decide +kernel
def t200888 : CertTree := (.conflictDup 0 3 4 7)
theorem t200888_ok : checkTreeNode 11 72 13 [8,1,12,7,6,4,11,0,2,3] [] [] t200888 = true := by
  decide +kernel
def t200887 : CertTree := (.dual 30 [(1,p 0xa94838a418420a34518828c2),(2,p 0x54a41c420c2c418820c2),(2,p 0x52101c318818c2)] [])
theorem t200887_ok : checkTreeNode 11 72 13 [8,1,0,7,6,4,11,0,2,3] [12] [] t200887 = true := by
  decide +kernel
def t200886 : CertTree := (.conflictDup 3 5 7 10)
theorem t200886_ok : checkTreeNode 11 72 13 [7,1,0,11,6,4,9,12,2,3] [] [] t200886 = true := by
  decide +kernel
def t200885 : CertTree := (.conflictDup 1 3 5 7)
theorem t200885_ok : checkTreeNode 11 72 13 [7,1,12,11,6,4,9,0,2,3] [] [] t200885 = true := by
  decide +kernel
def t200884 : CertTree := (.dual 30 [(1,p 0xa94838a418420a34518828c2),(2,p 0x54a41c420c2c418820c2),(2,p 0x52101c318818c2)] [])
theorem t200884_ok : checkTreeNode 11 72 13 [7,1,0,11,6,4,9,0,2,3] [12] [] t200884 = true := by
  decide +kernel
def t200883 : CertTree := (.conflictDup 5 7 7 10)
theorem t200883_ok : checkTreeNode 11 72 13 [7,1,0,9,6,4,12,11,2,3] [] [] t200883 = true := by
  decide +kernel
def t200882 : CertTree := (.conflictDup 1 3 7 9)
theorem t200882_ok : checkTreeNode 11 72 13 [7,1,12,9,6,4,0,11,2,3] [] [] t200882 = true := by
  decide +kernel
def t200881 : CertTree := (.dual 30 [(1,p 0xa94730839439c834518828c2),(2,p 0x54839839ca2c418820c2),(2,p 0x1e39cc1c318818c2),(1,p 0x39ce)] [])
theorem t200881_ok : checkTreeNode 11 72 13 [7,1,0,9,6,4,0,11,2,3] [12] [] t200881 = true := by
  decide +kernel
def t200880 : CertTree := (.conflictDup 4 6 7 9)
theorem t200880_ok : checkTreeNode 11 72 13 [8,1,0,6,10,4,7,12,2,3] [] [] t200880 = true := by
  decide +kernel
def t200879 : CertTree := (.conflictDup 0 3 4 7)
theorem t200879_ok : checkTreeNode 11 72 13 [8,1,12,6,10,4,7,0,2,3] [] [] t200879 = true := by
  decide +kernel
def t200878 : CertTree := (.dual 30 [(1,p 0xa94838a418420a34518828c2),(2,p 0x54a41c420c2c418820c2),(2,p 0x52101c318818c2)] [])
theorem t200878_ok : checkTreeNode 11 72 13 [8,1,0,6,10,4,7,0,2,3] [12] [] t200878 = true := by
  decide +kernel
def t200877 : CertTree := (.conflictDup 3 6 7 10)
theorem t200877_ok : checkTreeNode 11 72 13 [8,1,0,6,7,4,10,12,2,3] [] [] t200877 = true := by
  decide +kernel
def t200876 : CertTree := (.conflictDup 0 3 4 7)
theorem t200876_ok : checkTreeNode 11 72 13 [8,1,12,6,7,4,10,0,2,3] [] [] t200876 = true := by
  decide +kernel
def t200875 : CertTree := (.dual 30 [(1,p 0xa94838a418420a34518828c2),(2,p 0x54a41c420c2c418820c2),(2,p 0x52101c318818c2)] [])
theorem t200875_ok : checkTreeNode 11 72 13 [8,1,0,6,7,4,10,0,2,3] [12] [] t200875 = true := by
  decide +kernel
def t200874 : CertTree := (.advance 5 7 t216710)
theorem t200874_ok : checkTreeNode 11 72 13 [7,1,11,6,10,4,9,0,2,3] [] [] t200874 = true := by
  dsimp only [t200874, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t216710_ok]
  decide +kernel
def t200873 : CertTree := (.conflictDup 1 4 7 10)
theorem t200873_ok : checkTreeNode 11 72 13 [7,1,10,6,0,4,9,12,2,3] [] [] t200873 = true := by
  decide +kernel
def t200872 : CertTree := (.conflictDup 2 4 4 6)
theorem t200872_ok : checkTreeNode 11 72 13 [7,1,10,6,12,4,9,0,2,3] [] [] t200872 = true := by
  decide +kernel
def t200871 : CertTree := (.dual 30 [(1,p 0x1529071483111ca40c51852882942),(2,p 0x54a41c420c3c62902946),(2,p 0x29081a2948),(1,p 0x294a)] [])
theorem t200871_ok : checkTreeNode 11 72 13 [7,1,10,6,0,4,9,0,2,3] [12] [] t200871 = true := by
  decide +kernel
def t174249 : CertTree := (.branch false t200905 [(2,t200906),(3,t200907),(7,t200908)])
theorem t174249_ok : checkTreeNode 11 72 12 [8,1,0,0,7,4,6,0,2,3] [] [] t174249 = true := by
  dsimp only [t174249, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t200905_ok,t200906_ok,t200907_ok,t200908_ok]
  decide +kernel
def t174248 : CertTree := (.dual 4 [(1,p 0xd18a41220c4)] [])
theorem t174248_ok : checkTreeNode 11 72 12 [8,1,0,7,0,4,6,11,2,3] [] [] t174248 = true := by
  decide +kernel
def t174247 : CertTree := (.branch false t200902 [(2,t200903),(7,t200904)])
theorem t174247_ok : checkTreeNode 11 72 12 [8,1,0,7,11,4,6,0,2,3] [] [] t174247 = true := by
  dsimp only [t174247, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t200902_ok,t200903_ok,t200904_ok]
  decide +kernel
def t174246 : CertTree := (.advance 1 3 t200901)
theorem t174246_ok : checkTreeNode 11 72 12 [8,1,11,7,0,4,6,0,2,3] [] [] t174246 = true := by
  dsimp only [t174246, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t200901_ok]
  decide +kernel
def t174245 : CertTree := (.dual 30 [(1,p 0x2a520e290622394834518828c2),(2,p 0x2a520e21061e31482c418820c2),(2,p 0x29081a29481c318818c2),(1,p 0x294a)] [])
theorem t174245_ok : checkTreeNode 11 72 12 [8,1,0,7,0,4,6,0,2,3] [11] [] t174245 = true := by
  decide +kernel
def t174244 : CertTree := (.conflictDup 4 6 7 9)
theorem t174244_ok : checkTreeNode 11 72 12 [7,1,0,0,9,4,6,11,2,3] [] [] t174244 = true := by
  decide +kernel
def t174243 : CertTree := (.branch false t200898 [(2,t200899),(7,t200900)])
theorem t174243_ok : checkTreeNode 11 72 12 [7,1,0,11,9,4,6,0,2,3] [] [] t174243 = true := by
  dsimp only [t174243, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t200898_ok,t200899_ok,t200900_ok]
  decide +kernel
def t174242 : CertTree := (.conflictDup 0 3 4 7)
theorem t174242_ok : checkTreeNode 11 72 12 [7,1,11,0,9,4,6,0,2,3] [] [] t174242 = true := by
  decide +kernel
def t174241 : CertTree := (.dual 30 [(1,p 0x2a520e290610828f34518828c2),(2,p 0x15290710830d2c418820c2),(2,p 0x14840b1c318818c2),(1,p 0x2108)] [])
theorem t174241_ok : checkTreeNode 11 72 12 [7,1,0,0,9,4,6,0,2,3] [11] [] t174241 = true := by
  decide +kernel
def t174240 : CertTree := (.dual 4 [(1,p 0x1e294824318818c2)] [])
theorem t174240_ok : checkTreeNode 11 72 12 [7,1,0,9,0,4,6,11,2,3] [] [] t174240 = true := by
  decide +kernel
def t174239 : CertTree := (.branch false t200895 [(2,t200896),(7,t200897)])
theorem t174239_ok : checkTreeNode 11 72 12 [7,1,0,9,11,4,6,0,2,3] [] [] t174239 = true := by
  dsimp only [t174239, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t200895_ok,t200896_ok,t200897_ok]
  decide +kernel
def t174238 : CertTree := (.advance 1 3 t200894)
theorem t174238_ok : checkTreeNode 11 72 12 [7,1,11,9,0,4,6,0,2,3] [] [] t174238 = true := by
  dsimp only [t174238, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t200894_ok]
  decide +kernel
def t174237 : CertTree := (.dual 30 [(1,p 0x2a520e290622394834518828c2),(2,p 0x2a520e21061e31482c418820c2),(2,p 0x29081a29481c318818c2),(1,p 0x294a)] [])
theorem t174237_ok : checkTreeNode 11 72 12 [7,1,0,9,0,4,6,0,2,3] [11] [] t174237 = true := by
  decide +kernel
def t174236 : CertTree := (.branch false t200890 [(2,t200891),(3,t200892),(7,t200893)])
theorem t174236_ok : checkTreeNode 11 72 12 [8,1,0,0,6,4,7,0,2,3] [] [] t174236 = true := by
  dsimp only [t174236, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t200890_ok,t200891_ok,t200892_ok,t200893_ok]
  decide +kernel
def t174235 : CertTree := (.conflictDup 3 5 7 9)
theorem t174235_ok : checkTreeNode 11 72 12 [8,1,0,7,6,4,0,11,2,3] [] [] t174235 = true := by
  decide +kernel
def t174234 : CertTree := (.branch false t200887 [(2,t200888),(7,t200889)])
theorem t174234_ok : checkTreeNode 11 72 12 [8,1,0,7,6,4,11,0,2,3] [] [] t174234 = true := by
  dsimp only [t174234, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t200887_ok,t200888_ok,t200889_ok]
  decide +kernel
def t174233 : CertTree := (.dual 3 [(1,p 0xa9e39cc)] [])
theorem t174233_ok : checkTreeNode 11 72 12 [8,1,11,7,6,4,0,0,2,3] [] [] t174233 = true := by
  decide +kernel
def t174232 : CertTree := (.dual 30 [(1,p 0x2aa94730839439c834518828c2),(2,p 0x1554839839ca2c418820c2),(2,p 0xa9e39cc1c318818c2),(1,p 0x39ce)] [])
theorem t174232_ok : checkTreeNode 11 72 12 [8,1,0,7,6,4,0,0,2,3] [11] [] t174232 = true := by
  decide +kernel
def t174231 : CertTree := (.conflictDup 5 7 7 9)
theorem t174231_ok : checkTreeNode 11 72 12 [7,1,0,0,6,4,9,11,2,3] [] [] t174231 = true := by
  decide +kernel
def t174230 : CertTree := (.branch false t200884 [(2,t200885),(7,t200886)])
theorem t174230_ok : checkTreeNode 11 72 12 [7,1,0,11,6,4,9,0,2,3] [] [] t174230 = true := by
  dsimp only [t174230, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t200884_ok,t200885_ok,t200886_ok]
  decide +kernel
def t174229 : CertTree := (.conflictDup 0 3 4 7)
theorem t174229_ok : checkTreeNode 11 72 12 [7,1,11,0,6,4,9,0,2,3] [] [] t174229 = true := by
  decide +kernel
def t174228 : CertTree := (.dual 30 [(1,p 0x2a520e290610828f34518828c2),(2,p 0x15290710830d2c418820c2),(2,p 0x14840b1c318818c2),(1,p 0x2108)] [])
theorem t174228_ok : checkTreeNode 11 72 12 [7,1,0,0,6,4,9,0,2,3] [11] [] t174228 = true := by
  decide +kernel
def t174227 : CertTree := (.branch false t200881 [(2,t200882),(6,t200883)])
theorem t174227_ok : checkTreeNode 11 72 12 [7,1,0,9,6,4,0,11,2,3] [] [] t174227 = true := by
  dsimp only [t174227, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t200881_ok,t200882_ok,t200883_ok]
  decide +kernel
def t174226 : CertTree := (.conflictDup 3 5 5 7)
theorem t174226_ok : checkTreeNode 11 72 12 [7,1,0,9,6,4,11,0,2,3] [] [] t174226 = true := by
  decide +kernel
def t174225 : CertTree := (.conflictDup 0 3 3 6)
theorem t174225_ok : checkTreeNode 11 72 12 [7,1,11,9,6,4,0,0,2,3] [] [] t174225 = true := by
  decide +kernel
def t174224 : CertTree := (.dual 30 [(1,p 0x2aa94730839439c834518828c2),(2,p 0x1554839839ca2c418820c2),(2,p 0xa9e39cc1c318818c2),(1,p 0x39ce)] [])
theorem t174224_ok : checkTreeNode 11 72 12 [7,1,0,9,6,4,0,0,2,3] [11] [] t174224 = true := by
  decide +kernel
def t174223 : CertTree := (.branch false t200878 [(2,t200879),(7,t200880)])
theorem t174223_ok : checkTreeNode 11 72 12 [8,1,0,6,10,4,7,0,2,3] [] [] t174223 = true := by
  dsimp only [t174223, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t200878_ok,t200879_ok,t200880_ok]
  decide +kernel
def t174222 : CertTree := (.branch false t200875 [(2,t200876),(7,t200877)])
theorem t174222_ok : checkTreeNode 11 72 12 [8,1,0,6,7,4,10,0,2,3] [] [] t174222 = true := by
  dsimp only [t174222, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t200875_ok,t200876_ok,t200877_ok]
  decide +kernel
def t174221 : CertTree := (.conflictDup 4 6 7 10)
theorem t174221_ok : checkTreeNode 11 72 12 [7,1,0,6,11,4,9,10,2,3] [] [] t174221 = true := by
  decide +kernel
def t174220 : CertTree := (.conflictDup 1 3 7 9)
theorem t174220_ok : checkTreeNode 11 72 12 [7,1,11,6,0,4,9,10,2,3] [] [] t174220 = true := by
  decide +kernel
def t174219 : CertTree := (.dual 30 [(1,p 0x22394834518828c2),(2,p 0x1e31482c418820c2),(2,p 0x1a29481c318818c2),(1,p 0x294a)] [])
theorem t174219_ok : checkTreeNode 11 72 12 [7,1,0,6,0,4,9,10,2,3] [11] [] t174219 = true := by
  decide +kernel
def t174218 : CertTree := (.conflictDup 3 5 7 10)
theorem t174218_ok : checkTreeNode 11 72 12 [7,1,0,6,10,4,9,11,2,3] [] [] t174218 = true := by
  decide +kernel
def t174217 : CertTree := (.advance 1 3 t200874)
theorem t174217_ok : checkTreeNode 11 72 12 [7,1,11,6,10,4,9,0,2,3] [] [] t174217 = true := by
  dsimp only [t174217, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t200874_ok]
  decide +kernel
def t174216 : CertTree := (.dual 30 [(1,p 0xa94838a418420a34518828c2),(2,p 0x54a41c420c2c418820c2),(2,p 0x52101c318818c2)] [])
theorem t174216_ok : checkTreeNode 11 72 12 [7,1,0,6,10,4,9,0,2,3] [11] [] t174216 = true := by
  decide +kernel
def t174215 : CertTree := (.branch false t200871 [(4,t200872),(7,t200873)])
theorem t174215_ok : checkTreeNode 11 72 12 [7,1,10,6,0,4,9,0,2,3] [] [] t174215 = true := by
  dsimp only [t174215, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t200871_ok,t200872_ok,t200873_ok]
  decide +kernel
def t174214 : CertTree := (.conflictDup 4 6 7 9)
theorem t174214_ok : checkTreeNode 11 72 12 [7,1,0,6,9,4,10,11,2,3] [] [] t174214 = true := by
  decide +kernel
def t174213 : CertTree := (.conflictDup 0 3 3 6)
theorem t174213_ok : checkTreeNode 11 72 12 [7,1,11,6,9,4,10,0,2,3] [] [] t174213 = true := by
  decide +kernel
def t174212 : CertTree := (.dual 30 [(1,p 0xa94838a418420a34518828c2),(2,p 0x54a41c420c2c418820c2),(2,p 0x52101c318818c2)] [])
theorem t174212_ok : checkTreeNode 11 72 12 [7,1,0,6,9,4,10,0,2,3] [11] [] t174212 = true := by
  decide +kernel
def t139486 : CertTree := (.advance 4 6 t174249)
theorem t139486_ok : checkTreeNode 11 72 11 [8,1,0,0,7,4,6,0,2,3] [] [] t139486 = true := by
  dsimp only [t139486, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t174249_ok]
  decide +kernel
def t139485 : CertTree := (.branch false t174245 [(2,t174246),(4,t174247),(7,t174248)])
theorem t139485_ok : checkTreeNode 11 72 11 [8,1,0,7,0,4,6,0,2,3] [] [] t139485 = true := by
  dsimp only [t139485, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t174245_ok,t174246_ok,t174247_ok,t174248_ok]
  decide +kernel
def t139484 : CertTree := (.branch false t174241 [(2,t174242),(3,t174243),(7,t174244)])
theorem t139484_ok : checkTreeNode 11 72 11 [7,1,0,0,9,4,6,0,2,3] [] [] t139484 = true := by
  dsimp only [t139484, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t174241_ok,t174242_ok,t174243_ok,t174244_ok]
  decide +kernel
def t139483 : CertTree := (.branch false t174237 [(2,t174238),(4,t174239),(7,t174240)])
theorem t139483_ok : checkTreeNode 11 72 11 [7,1,0,9,0,4,6,0,2,3] [] [] t139483 = true := by
  dsimp only [t139483, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t174237_ok,t174238_ok,t174239_ok,t174240_ok]
  decide +kernel
def t139482 : CertTree := (.advance 5 7 t174236)
theorem t139482_ok : checkTreeNode 11 72 11 [8,1,0,0,6,4,7,0,2,3] [] [] t139482 = true := by
  dsimp only [t139482, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t174236_ok]
  decide +kernel
def t139481 : CertTree := (.branch false t174232 [(2,t174233),(6,t174234),(7,t174235)])
theorem t139481_ok : checkTreeNode 11 72 11 [8,1,0,7,6,4,0,0,2,3] [] [] t139481 = true := by
  dsimp only [t139481, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t174232_ok,t174233_ok,t174234_ok,t174235_ok]
  decide +kernel
def t139480 : CertTree := (.branch false t174228 [(2,t174229),(3,t174230),(7,t174231)])
theorem t139480_ok : checkTreeNode 11 72 11 [7,1,0,0,6,4,9,0,2,3] [] [] t139480 = true := by
  dsimp only [t139480, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t174228_ok,t174229_ok,t174230_ok,t174231_ok]
  decide +kernel
def t139479 : CertTree := (.branch false t174224 [(2,t174225),(6,t174226),(7,t174227)])
theorem t139479_ok : checkTreeNode 11 72 11 [7,1,0,9,6,4,0,0,2,3] [] [] t139479 = true := by
  dsimp only [t139479, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t174224_ok,t174225_ok,t174226_ok,t174227_ok]
  decide +kernel
def t139478 : CertTree := (.dual 10002 [(1667,p 0x1a314824418820c2),(3333,p 0x294a)] [])
theorem t139478_ok : checkTreeNode 11 72 11 [8,1,0,6,0,4,7,10,2,3] [] [] t139478 = true := by
  decide +kernel
def t139477 : CertTree := (.advance 5 7 t174223)
theorem t139477_ok : checkTreeNode 11 72 11 [8,1,0,6,10,4,7,0,2,3] [] [] t139477 = true := by
  dsimp only [t139477, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t174223_ok]
  decide +kernel
def t139476 : CertTree := (.conflictDup 1 3 5 7)
theorem t139476_ok : checkTreeNode 11 72 11 [8,1,10,6,0,4,7,0,2,3] [] [] t139476 = true := by
  decide +kernel
def t139475 : CertTree := (.dual 30 [(1,p 0x2a520e290622394834518828c2),(2,p 0x2a520e21061e31482c418820c2),(2,p 0x29081a29481c318818c2),(1,p 0x294a)] [])
theorem t139475_ok : checkTreeNode 11 72 11 [8,1,0,6,0,4,7,0,2,3] [10] [] t139475 = true := by
  decide +kernel
def t139474 : CertTree := (.dual 2 [(1,p 0x1ce70e18c4),(1,p 0x39ce)] [])
theorem t139474_ok : checkTreeNode 11 72 11 [8,1,0,6,7,4,0,10,2,3] [] [] t139474 = true := by
  decide +kernel
def t139473 : CertTree := (.advance 4 6 t174222)
theorem t139473_ok : checkTreeNode 11 72 11 [8,1,0,6,7,4,10,0,2,3] [] [] t139473 = true := by
  dsimp only [t139473, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t174222_ok]
  decide +kernel
def t139472 : CertTree := (.conflictDup 1 3 4 6)
theorem t139472_ok : checkTreeNode 11 72 11 [8,1,10,6,7,4,0,0,2,3] [] [] t139472 = true := by
  decide +kernel
def t139471 : CertTree := (.dual 30 [(1,p 0x2aa94730839439c834518828c2),(2,p 0x1554839839ca2c418820c2),(2,p 0xa9e39cc1c318818c2),(1,p 0x39ce)] [])
theorem t139471_ok : checkTreeNode 11 72 11 [8,1,0,6,7,4,0,0,2,3] [10] [] t139471 = true := by
  decide +kernel
def t139470 : CertTree := (.conflictDup 5 7 7 10)
theorem t139470_ok : checkTreeNode 11 72 11 [7,1,0,6,0,4,10,9,2,3] [] [] t139470 = true := by
  decide +kernel
def t139469 : CertTree := (.conflictDup 4 6 7 10)
theorem t139469_ok : checkTreeNode 11 72 11 [7,1,0,6,10,4,0,9,2,3] [] [] t139469 = true := by
  decide +kernel
def t139468 : CertTree := (.conflictDup 1 3 7 9)
theorem t139468_ok : checkTreeNode 11 72 11 [7,1,10,6,0,4,0,9,2,3] [] [] t139468 = true := by
  decide +kernel
def t139467 : CertTree := (.dual 30 [(1,p 0x1528e622394834518828c2),(2,p 0x1520e61e31482c418820c2),(2,p 0xf1ce61a29481c318818c2),(1,p 0x739c294a)] [])
theorem t139467_ok : checkTreeNode 11 72 11 [7,1,0,6,0,4,0,9,2,3] [10] [] t139467 = true := by
  decide +kernel
def t139466 : CertTree := (.branch false t174219 [(2,t174220),(4,t174221)])
theorem t139466_ok : checkTreeNode 11 72 11 [7,1,0,6,0,4,9,10,2,3] [] [] t139466 = true := by
  dsimp only [t139466, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t174219_ok,t174220_ok,t174221_ok]
  decide +kernel
def t139465 : CertTree := (.branch false t174216 [(2,t174217),(7,t174218)])
theorem t139465_ok : checkTreeNode 11 72 11 [7,1,0,6,10,4,9,0,2,3] [] [] t139465 = true := by
  dsimp only [t139465, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t174216_ok,t174217_ok,t174218_ok]
  decide +kernel
def t139464 : CertTree := (.advance 1 3 t174215)
theorem t139464_ok : checkTreeNode 11 72 11 [7,1,10,6,0,4,9,0,2,3] [] [] t139464 = true := by
  dsimp only [t139464, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t174215_ok]
  decide +kernel
def t139463 : CertTree := (.dual 30 [(1,p 0x2a520e290622394834518828c2),(2,p 0x2a520e21061e31482c418820c2),(2,p 0x29081a29481c318818c2),(1,p 0x294a)] [])
theorem t139463_ok : checkTreeNode 11 72 11 [7,1,0,6,0,4,9,0,2,3] [10] [] t139463 = true := by
  decide +kernel
def t139462 : CertTree := (.conflictDup 3 5 7 10)
theorem t139462_ok : checkTreeNode 11 72 11 [7,1,0,6,9,4,0,10,2,3] [] [] t139462 = true := by
  decide +kernel
def t139461 : CertTree := (.branch false t174212 [(2,t174213),(7,t174214)])
theorem t139461_ok : checkTreeNode 11 72 11 [7,1,0,6,9,4,10,0,2,3] [] [] t139461 = true := by
  dsimp only [t139461, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t174212_ok,t174213_ok,t174214_ok]
  decide +kernel
def t139460 : CertTree := (.dual 2 [(1,p 0x99e39cc)] [])
theorem t139460_ok : checkTreeNode 11 72 11 [7,1,10,6,9,4,0,0,2,3] [] [] t139460 = true := by
  decide +kernel
def t139459 : CertTree := (.dual 30 [(1,p 0x2aa94730839439c834518828c2),(2,p 0x1554839839ca2c418820c2),(2,p 0xa9e39cc1c318818c2),(1,p 0x39ce)] [])
theorem t139459_ok : checkTreeNode 11 72 11 [7,1,0,6,9,4,0,0,2,3] [10] [] t139459 = true := by
  decide +kernel
def t100395 : CertTree := (.advance 5 7 t139486)
theorem t100395_ok : checkTreeNode 11 72 10 [8,1,0,0,7,4,6,0,2,3] [] [] t100395 = true := by
  dsimp only [t100395, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t139486_ok]
  decide +kernel
def t100394 : CertTree := (.advance 5 7 t139485)
theorem t100394_ok : checkTreeNode 11 72 10 [8,1,0,7,0,4,6,0,2,3] [] [] t100394 = true := by
  dsimp only [t100394, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t139485_ok]
  decide +kernel
def t100393 : CertTree := (.dual 30 [(1,p 0x44f34518828c2),(2,p 0x3cd2c418820c2),(2,p 0x34b1c318818c2),(1,p 0x162108)] [])
theorem t100393_ok : checkTreeNode 11 72 10 [7,1,0,0,0,4,6,9,2,3] [] [] t100393 = true := by
  decide +kernel
def t100392 : CertTree := (.advance 5 7 t139484)
theorem t100392_ok : checkTreeNode 11 72 10 [7,1,0,0,9,4,6,0,2,3] [] [] t100392 = true := by
  dsimp only [t100392, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t139484_ok]
  decide +kernel
def t100391 : CertTree := (.advance 5 7 t139483)
theorem t100391_ok : checkTreeNode 11 72 10 [7,1,0,9,0,4,6,0,2,3] [] [] t100391 = true := by
  dsimp only [t100391, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t139483_ok]
  decide +kernel
def t100390 : CertTree := (.conflictDup 1 3 5 7)
theorem t100390_ok : checkTreeNode 11 72 10 [7,1,9,0,0,4,6,0,2,3] [] [] t100390 = true := by
  decide +kernel
def t100389 : CertTree := (.dual 30 [(1,p 0x54a41c520c44f34518828c2),(2,p 0x54a41c420c3cd2c418820c2),(2,p 0x521034b1c318818c2),(1,p 0x162108)] [])
theorem t100389_ok : checkTreeNode 11 72 10 [7,1,0,0,0,4,6,0,2,3] [9] [] t100389 = true := by
  decide +kernel
def t100388 : CertTree := (.advance 4 6 t139482)
theorem t100388_ok : checkTreeNode 11 72 10 [8,1,0,0,6,4,7,0,2,3] [] [] t100388 = true := by
  dsimp only [t100388, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t139482_ok]
  decide +kernel
def t100387 : CertTree := (.advance 4 6 t139481)
theorem t100387_ok : checkTreeNode 11 72 10 [8,1,0,7,6,4,0,0,2,3] [] [] t100387 = true := by
  dsimp only [t100387, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t139481_ok]
  decide +kernel
def t100386 : CertTree := (.dual 5000 [(294,p 0x1528e610728f18830a410b),(1765,p 0x1ce7084205)] [])
theorem t100386_ok : checkTreeNode 11 72 10 [0,1,7,0,6,4,0,9,2,3] [] [] t100386 = true := by
  decide +kernel
def t100385 : CertTree := (.dual 2501 [(139,p 0x2a520e290612828f18830c4109),(486,p 0x2508084205),(486,p 0x84205)] [])
theorem t100385_ok : checkTreeNode 11 72 10 [0,1,7,0,6,4,9,0,2,3] [] [] t100385 = true := by
  decide +kernel
def t100384 : CertTree := (.dual 30 [(1,p 0xaaa51cc20e50e720b),(2,p 0x55520e60e7289),(2,p 0x2a78e7307),(1,p 0xe7385),(9,p 0x3)] [])
theorem t100384_ok : checkTreeNode 11 72 10 [0,1,7,9,6,4,0,0,2,3] [] [] t100384 = true := by
  decide +kernel
def t100383 : CertTree := (.conflictDup 0 2 4 6)
theorem t100383_ok : checkTreeNode 11 72 10 [9,1,7,0,6,4,0,0,2,3] [] [] t100383 = true := by
  decide +kernel
def t100382 : CertTree := (.dual 30 [(1,p 0x55528e610728f18830a410b),(2,p 0x55520e60e728d1483084109),(2,p 0x54f1ce60a4207),(1,p 0x1ce7084205),(9,p 0x3)] [])
theorem t100382_ok : checkTreeNode 11 72 10 [0,1,7,0,6,4,0,0,2,3] [9] [] t100382 = true := by
  decide +kernel
def t100381 : CertTree := (.dual 2 [(1,p 0x3c739848e18c4),(1,p 0x2108)] [])
theorem t100381_ok : checkTreeNode 11 72 10 [7,1,0,0,6,4,0,9,2,3] [] [] t100381 = true := by
  decide +kernel
def t100380 : CertTree := (.advance 4 6 t139480)
theorem t100380_ok : checkTreeNode 11 72 10 [7,1,0,0,6,4,9,0,2,3] [] [] t100380 = true := by
  dsimp only [t100380, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t139480_ok]
  decide +kernel
def t100379 : CertTree := (.advance 4 6 t139479)
theorem t100379_ok : checkTreeNode 11 72 10 [7,1,0,9,6,4,0,0,2,3] [] [] t100379 = true := by
  dsimp only [t100379, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t139479_ok]
  decide +kernel
def t100378 : CertTree := (.conflictDup 1 3 4 6)
theorem t100378_ok : checkTreeNode 11 72 10 [7,1,9,0,6,4,0,0,2,3] [] [] t100378 = true := by
  decide +kernel
def t100377 : CertTree := (.dual 30 [(1,p 0x55528e610728f34518828c2),(2,p 0x55520e60e728d2c418820c2),(2,p 0x2a78e730b1c318818c2),(1,p 0x739c2108)] [])
theorem t100377_ok : checkTreeNode 11 72 10 [7,1,0,0,6,4,0,0,2,3] [9] [] t100377 = true := by
  decide +kernel
def t100376 : CertTree := (.branch false t139475 [(2,t139476),(4,t139477),(7,t139478)])
theorem t100376_ok : checkTreeNode 11 72 10 [8,1,0,6,0,4,7,0,2,3] [] [] t100376 = true := by
  dsimp only [t100376, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t139475_ok,t139476_ok,t139477_ok,t139478_ok]
  decide +kernel
def t100375 : CertTree := (.branch false t139471 [(2,t139472),(6,t139473),(7,t139474)])
theorem t100375_ok : checkTreeNode 11 72 10 [8,1,0,6,7,4,0,0,2,3] [] [] t100375 = true := by
  dsimp only [t100375, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t139471_ok,t139472_ok,t139473_ok,t139474_ok]
  decide +kernel
def t100374 : CertTree := (.branch false t139467 [(2,t139468),(4,t139469),(6,t139470)])
theorem t100374_ok : checkTreeNode 11 72 10 [7,1,0,6,0,4,0,9,2,3] [] [] t100374 = true := by
  dsimp only [t100374, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t139467_ok,t139468_ok,t139469_ok,t139470_ok]
  decide +kernel
def t100373 : CertTree := (.branch false t139463 [(2,t139464),(4,t139465),(7,t139466)])
theorem t100373_ok : checkTreeNode 11 72 10 [7,1,0,6,0,4,9,0,2,3] [] [] t100373 = true := by
  dsimp only [t100373, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t139463_ok,t139464_ok,t139465_ok,t139466_ok]
  decide +kernel
def t100372 : CertTree := (.branch false t139459 [(2,t139460),(6,t139461),(7,t139462)])
theorem t100372_ok : checkTreeNode 11 72 10 [7,1,0,6,9,4,0,0,2,3] [] [] t100372 = true := by
  dsimp only [t100372, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t139459_ok,t139460_ok,t139461_ok,t139462_ok]
  decide +kernel
def t100371 : CertTree := (.dual 10000 [(3333,p 0x54f1ce61a2948),(3334,p 0x39ce)] [])
theorem t100371_ok : checkTreeNode 11 72 10 [7,1,9,6,0,4,0,0,2,3] [] [] t100371 = true := by
  decide +kernel
def t100370 : CertTree := (.dual 30 [(1,p 0x55528e622394834518828c2),(2,p 0x55520e61e31482c418820c2),(2,p 0x54f1ce61a29481c318818c2),(1,p 0x739c294a)] [])
theorem t100370_ok : checkTreeNode 11 72 10 [7,1,0,6,0,4,0,0,2,3] [9] [] t100370 = true := by
  decide +kernel
def t100369 : CertTree := (.dual 30 [(1,p 0x44f18830a410b),(2,p 0x3cd1483084109),(2,p 0x68a4207),(1,p 0x5884205),(9,p 0x3)] [])
theorem t100369_ok : checkTreeNode 11 72 10 [0,1,6,0,0,4,8,9,2,3] [] [] t100369 = true := by
  decide +kernel
def t100368 : CertTree := (.dual 2501 [(139,p 0x2a520e290612828f18830c4109),(486,p 0x2508084205),(486,p 0x84205)] [])
theorem t100368_ok : checkTreeNode 11 72 10 [0,1,6,0,9,4,8,0,2,3] [] [] t100368 = true := by
  decide +kernel
def t100367 : CertTree := (.dual 3 [(1,p 0xa42068a5207)] [])
theorem t100367_ok : checkTreeNode 11 72 10 [0,1,6,9,0,4,8,0,2,3] [] [] t100367 = true := by
  decide +kernel
def t100366 : CertTree := (.dual 5 [(1,p 0x14840d24420c2104),(1,p 0x25081a2108),(1,p 0x162108)] [])
theorem t100366_ok : checkTreeNode 11 72 10 [9,1,6,0,0,4,8,0,2,3] [] [] t100366 = true := by
  decide +kernel
def t100365 : CertTree := (.dual 30 [(1,p 0x54a41c520c44f18830a410b),(2,p 0x54a41c420c3cd1483084109),(2,p 0xa42068a4207),(1,p 0x5884205),(9,p 0x3)] [])
theorem t100365_ok : checkTreeNode 11 72 10 [0,1,6,0,0,4,8,0,2,3] [9] [] t100365 = true := by
  decide +kernel
def t100364 : CertTree := (.dual 5000 [(294,p 0x1528e610728f18830a410b),(1765,p 0x1ce7084205)] [])
theorem t100364_ok : checkTreeNode 11 72 10 [0,1,6,0,8,4,0,9,2,3] [] [] t100364 = true := by
  decide +kernel
def t100363 : CertTree := (.dual 2501 [(139,p 0x2a520e290612828f18830c4109),(486,p 0x2508084205),(486,p 0x84205)] [])
theorem t100363_ok : checkTreeNode 11 72 10 [0,1,6,0,8,4,9,0,2,3] [] [] t100363 = true := by
  decide +kernel
def t100362 : CertTree := (.dual 30 [(1,p 0xaaa51cc20e50e720b),(2,p 0x55520e60e7289),(2,p 0x2a78e7307),(1,p 0xe7385),(9,p 0x3)] [])
theorem t100362_ok : checkTreeNode 11 72 10 [0,1,6,9,8,4,0,0,2,3] [] [] t100362 = true := by
  decide +kernel
def t100361 : CertTree := (.dual 10001 [(1429,p 0xa9e39cc2c420c2104),(2857,p 0x133c73982108),(1428,p 0x739c2108)] [])
theorem t100361_ok : checkTreeNode 11 72 10 [9,1,6,0,8,4,0,0,2,3] [] [] t100361 = true := by
  decide +kernel
def t100360 : CertTree := (.dual 30 [(1,p 0x55528e610728f18830a410b),(2,p 0x55520e60e728d1483084109),(2,p 0x54f1ce60a4207),(1,p 0x1ce7084205),(9,p 0x3)] [])
theorem t100360_ok : checkTreeNode 11 72 10 [0,1,6,0,8,4,0,0,2,3] [9] [] t100360 = true := by
  decide +kernel
def t62009 : CertTree := (.conflictDup 5 7 7 9)
theorem t62009_ok : checkTreeNode 11 72 9 [0,1,0,0,7,4,6,8,2,3] [] [] t62009 = true := by
  decide +kernel
def t62008 : CertTree := (.dual 9998 [(714,p 0x2a520e290614828941078e310d),(2857,p 0x5)] [])
theorem t62008_ok : checkTreeNode 11 72 9 [0,1,0,8,7,4,6,0,2,3] [] [] t62008 = true := by
  decide +kernel
def t62007 : CertTree := (.dual 9999 [(833,p 0x2a520e290614828f18830c410b),(2917,p 0x5)] [])
theorem t62007_ok : checkTreeNode 11 72 9 [0,1,8,0,7,4,6,0,2,3] [] [] t62007 = true := by
  decide +kernel
def t62006 : CertTree := (.advance 0 2 t100395)
theorem t62006_ok : checkTreeNode 11 72 9 [8,1,0,0,7,4,6,0,2,3] [] [] t62006 = true := by
  dsimp only [t62006, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t100395_ok]
  decide +kernel
def t62005 : CertTree := (.dual 30 [(1,p 0x54a41c520c21051e68a310b),(2,p 0x2a520e21061a5883109),(2,p 0x2908163863107),(1,p 0x84205),(9,p 0x3)] [])
theorem t62005_ok : checkTreeNode 11 72 9 [0,1,0,0,7,4,6,0,2,3] [8] [] t62005 = true := by
  decide +kernel
def t62004 : CertTree := (.conflictDup 5 7 7 9)
theorem t62004_ok : checkTreeNode 11 72 9 [0,1,0,7,0,4,6,8,2,3] [] [] t62004 = true := by
  decide +kernel
def t62003 : CertTree := (.dual 9998 [(714,p 0x2a520e290614828941078e310d),(2857,p 0x5)] [])
theorem t62003_ok : checkTreeNode 11 72 9 [0,1,0,7,8,4,6,0,2,3] [] [] t62003 = true := by
  decide +kernel
def t62002 : CertTree := (.dual 16 [(1,p 0x2a520e29061e394818a30c5109),(1,p 0x15290710830f18a40a5189),(4,p 0x5)] [])
theorem t62002_ok : checkTreeNode 11 72 9 [0,1,8,7,0,4,6,0,2,3] [] [] t62002 = true := by
  decide +kernel
def t62001 : CertTree := (.advance 0 2 t100394)
theorem t62001_ok : checkTreeNode 11 72 9 [8,1,0,7,0,4,6,0,2,3] [] [] t62001 = true := by
  dsimp only [t62001, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t100394_ok]
  decide +kernel
def t62000 : CertTree := (.dual 30 [(1,p 0x54a41c520c44729068a310b),(2,p 0x54a41c420c3c62905883109),(2,p 0x52103452903863107),(1,p 0xa5285),(9,p 0x3)] [])
theorem t62000_ok : checkTreeNode 11 72 9 [0,1,0,7,0,4,6,0,2,3] [8] [] t62000 = true := by
  decide +kernel
def t61999 : CertTree := (.branch false t100389 [(2,t100390),(3,t100391),(4,t100392),(7,t100393)])
theorem t61999_ok : checkTreeNode 11 72 9 [7,1,0,0,0,4,6,0,2,3] [] [] t61999 = true := by
  dsimp only [t61999, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t100389_ok,t100390_ok,t100391_ok,t100392_ok,t100393_ok]
  decide +kernel
def t61998 : CertTree := (.conflictDup 4 6 7 9)
theorem t61998_ok : checkTreeNode 11 72 9 [0,1,0,0,6,4,7,8,2,3] [] [] t61998 = true := by
  decide +kernel
def t61997 : CertTree := (.dual 9998 [(714,p 0x2a520e290614828941078e310d),(2857,p 0x5)] [])
theorem t61997_ok : checkTreeNode 11 72 9 [0,1,0,8,6,4,7,0,2,3] [] [] t61997 = true := by
  decide +kernel
def t61996 : CertTree := (.dual 9999 [(833,p 0x2a520e290614828f18830c410b),(2917,p 0x5)] [])
theorem t61996_ok : checkTreeNode 11 72 9 [0,1,8,0,6,4,7,0,2,3] [] [] t61996 = true := by
  decide +kernel
def t61995 : CertTree := (.advance 0 2 t100388)
theorem t61995_ok : checkTreeNode 11 72 9 [8,1,0,0,6,4,7,0,2,3] [] [] t61995 = true := by
  dsimp only [t61995, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t100388_ok]
  decide +kernel
def t61994 : CertTree := (.dual 30 [(1,p 0x54a41c520c21051e68a310b),(2,p 0x2a520e21061a5883109),(2,p 0x2908163863107),(1,p 0x84205),(9,p 0x3)] [])
theorem t61994_ok : checkTreeNode 11 72 9 [0,1,0,0,6,4,7,0,2,3] [8] [] t61994 = true := by
  decide +kernel
def t61993 : CertTree := (.conflictDup 3 5 7 10)
theorem t61993_ok : checkTreeNode 11 72 9 [0,1,0,7,6,4,0,8,2,3] [] [] t61993 = true := by
  decide +kernel
def t61992 : CertTree := (.dual 9998 [(714,p 0x2a520e290614828941078e310d),(2857,p 0x5)] [])
theorem t61992_ok : checkTreeNode 11 72 9 [0,1,0,7,6,4,8,0,2,3] [] [] t61992 = true := by
  decide +kernel
def t61991 : CertTree := (.dual 30 [(1,p 0xaaa51cc20e50e720b),(2,p 0x55520e60e7289),(2,p 0x2a78e7307),(1,p 0xe7385),(9,p 0x3)] [])
theorem t61991_ok : checkTreeNode 11 72 9 [0,1,8,7,6,4,0,0,2,3] [] [] t61991 = true := by
  decide +kernel
def t61990 : CertTree := (.advance 0 2 t100387)
theorem t61990_ok : checkTreeNode 11 72 9 [8,1,0,7,6,4,0,0,2,3] [] [] t61990 = true := by
  dsimp only [t61990, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t100387_ok]
  decide +kernel
def t61989 : CertTree := (.dual 30 [(1,p 0x55528e610728739068a310b),(2,p 0x2aa9073073945883109),(2,p 0x153c73983863107),(1,p 0xe7385),(9,p 0x3)] [])
theorem t61989_ok : checkTreeNode 11 72 9 [0,1,0,7,6,4,0,0,2,3] [8] [] t61989 = true := by
  decide +kernel
def t61988 : CertTree := (.branch false t100382 [(0,t100383),(3,t100384),(6,t100385),(7,t100386)])
theorem t61988_ok : checkTreeNode 11 72 9 [0,1,7,0,6,4,0,0,2,3] [] [] t61988 = true := by
  dsimp only [t61988, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t100382_ok,t100383_ok,t100384_ok,t100385_ok,t100386_ok]
  decide +kernel
def t61987 : CertTree := (.branch false t100377 [(2,t100378),(3,t100379),(6,t100380),(7,t100381)])
theorem t61987_ok : checkTreeNode 11 72 9 [7,1,0,0,6,4,0,0,2,3] [] [] t61987 = true := by
  dsimp only [t61987, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t100377_ok,t100378_ok,t100379_ok,t100380_ok,t100381_ok]
  decide +kernel
def t61986 : CertTree := (.conflictDup 5 7 7 10)
theorem t61986_ok : checkTreeNode 11 72 9 [0,1,0,6,0,4,8,7,2,3] [] [] t61986 = true := by
  decide +kernel
def t61985 : CertTree := (.conflictDup 4 6 7 10)
theorem t61985_ok : checkTreeNode 11 72 9 [0,1,0,6,8,4,0,7,2,3] [] [] t61985 = true := by
  decide +kernel
def t61984 : CertTree := (.conflictDup 1 3 7 9)
theorem t61984_ok : checkTreeNode 11 72 9 [0,1,8,6,0,4,0,7,2,3] [] [] t61984 = true := by
  decide +kernel
def t61983 : CertTree := (.conflictDup 0 2 7 9)
theorem t61983_ok : checkTreeNode 11 72 9 [8,1,0,6,0,4,0,7,2,3] [] [] t61983 = true := by
  decide +kernel
def t61982 : CertTree := (.dual 30 [(1,p 0x2a51cc44729068a310b),(2,p 0x2a41cc3c62905883109),(2,p 0x1e39cc3452903863107),(1,p 0x1ce70a5285),(9,p 0x3)] [])
theorem t61982_ok : checkTreeNode 11 72 9 [0,1,0,6,0,4,0,7,2,3] [8] [] t61982 = true := by
  decide +kernel
def t61981 : CertTree := (.dual 30 [(1,p 0x44729068a310b),(2,p 0x3c62905883109),(2,p 0x3452903863107),(1,p 0xa5285),(9,p 0x3)] [])
theorem t61981_ok : checkTreeNode 11 72 9 [0,1,0,6,0,4,7,8,2,3] [] [] t61981 = true := by
  decide +kernel
def t61980 : CertTree := (.dual 9998 [(714,p 0x2a520e290614828941078e310d),(2857,p 0x5)] [])
theorem t61980_ok : checkTreeNode 11 72 9 [0,1,0,6,8,4,7,0,2,3] [] [] t61980 = true := by
  decide +kernel
def t61979 : CertTree := (.dual 16 [(1,p 0x2a520e29061e394818a30c5109),(1,p 0x15290710830f18a40a5189),(4,p 0x5)] [])
theorem t61979_ok : checkTreeNode 11 72 9 [0,1,8,6,0,4,7,0,2,3] [] [] t61979 = true := by
  decide +kernel
def t61978 : CertTree := (.advance 0 2 t100376)
theorem t61978_ok : checkTreeNode 11 72 9 [8,1,0,6,0,4,7,0,2,3] [] [] t61978 = true := by
  dsimp only [t61978, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t100376_ok]
  decide +kernel
def t61977 : CertTree := (.dual 30 [(1,p 0x54a41c520c44729068a310b),(2,p 0x54a41c420c3c62905883109),(2,p 0x52103452903863107),(1,p 0xa5285),(9,p 0x3)] [])
theorem t61977_ok : checkTreeNode 11 72 9 [0,1,0,6,0,4,7,0,2,3] [8] [] t61977 = true := by
  decide +kernel
def t61976 : CertTree := (.conflictDup 3 5 7 10)
theorem t61976_ok : checkTreeNode 11 72 9 [0,1,0,6,7,4,0,8,2,3] [] [] t61976 = true := by
  decide +kernel
def t61975 : CertTree := (.dual 9998 [(714,p 0x2a520e290614828941078e310d),(2857,p 0x5)] [])
theorem t61975_ok : checkTreeNode 11 72 9 [0,1,0,6,7,4,8,0,2,3] [] [] t61975 = true := by
  decide +kernel
def t61974 : CertTree := (.dual 30 [(1,p 0xaaa51cc20e50e720b),(2,p 0x55520e60e7289),(2,p 0x2a78e7307),(1,p 0xe7385),(9,p 0x3)] [])
theorem t61974_ok : checkTreeNode 11 72 9 [0,1,8,6,7,4,0,0,2,3] [] [] t61974 = true := by
  decide +kernel
def t61973 : CertTree := (.advance 0 2 t100375)
theorem t61973_ok : checkTreeNode 11 72 9 [8,1,0,6,7,4,0,0,2,3] [] [] t61973 = true := by
  dsimp only [t61973, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t100375_ok]
  decide +kernel
def t61972 : CertTree := (.dual 30 [(1,p 0x55528e610728739068a310b),(2,p 0x2aa9073073945883109),(2,p 0x153c73983863107),(1,p 0xe7385),(9,p 0x3)] [])
theorem t61972_ok : checkTreeNode 11 72 9 [0,1,0,6,7,4,0,0,2,3] [8] [] t61972 = true := by
  decide +kernel
def t61971 : CertTree := (.branch false t100370 [(2,t100371),(4,t100372),(6,t100373),(7,t100374)])
theorem t61971_ok : checkTreeNode 11 72 9 [7,1,0,6,0,4,0,0,2,3] [] [] t61971 = true := by
  dsimp only [t61971, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t100370_ok,t100371_ok,t100372_ok,t100373_ok,t100374_ok]
  decide +kernel
def t61970 : CertTree := (.dual 5000 [(294,p 0x2a51cc44f18830a410b),(1765,p 0x739c5884205)] [])
theorem t61970_ok : checkTreeNode 11 72 9 [0,1,6,0,0,4,0,8,2,3] [] [] t61970 = true := by
  decide +kernel
def t61969 : CertTree := (.branch false t100365 [(0,t100366),(3,t100367),(4,t100368),(7,t100369)])
theorem t61969_ok : checkTreeNode 11 72 9 [0,1,6,0,0,4,8,0,2,3] [] [] t61969 = true := by
  dsimp only [t61969, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t100365_ok,t100366_ok,t100367_ok,t100368_ok,t100369_ok]
  decide +kernel
def t61968 : CertTree := (.branch false t100360 [(0,t100361),(3,t100362),(6,t100363),(7,t100364)])
theorem t61968_ok : checkTreeNode 11 72 9 [0,1,6,0,8,4,0,0,2,3] [] [] t61968 = true := by
  dsimp only [t61968, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t100360_ok,t100361_ok,t100362_ok,t100363_ok,t100364_ok]
  decide +kernel
def t61967 : CertTree := (.dual 3 [(1,p 0x153c739868a5207)] [])
theorem t61967_ok : checkTreeNode 11 72 9 [0,1,6,8,0,4,0,0,2,3] [] [] t61967 = true := by
  decide +kernel
def t61966 : CertTree := (.dual 10000 [(3333,p 0x2a78e730d24420c2104),(3334,p 0x739c294a)] [])
theorem t61966_ok : checkTreeNode 11 72 9 [8,1,6,0,0,4,0,0,2,3] [] [] t61966 = true := by
  decide +kernel
def t61965 : CertTree := (.dual 30 [(1,p 0xaaa51cc44f18830a410b),(2,p 0xaaa41cc3cd1483084109),(2,p 0x153c739868a4207),(1,p 0x739c5884205),(9,p 0x3)] [])
theorem t61965_ok : checkTreeNode 11 72 9 [0,1,6,0,0,4,0,0,2,3] [8] [] t61965 = true := by
  decide +kernel
def t31727 : CertTree := (.dual 30 [(1,p 0x89e68a310b),(2,p 0x79a5883109),(2,p 0x6963863107),(1,p 0x5884205),(9,p 0x3)] [])
theorem t31727_ok : checkTreeNode 11 72 8 [0,1,0,0,0,4,6,7,2,3] [] [] t31727 = true := by
  decide +kernel
def t31726 : CertTree := (.branch false t62005 [(0,t62006),(2,t62007),(3,t62008),(7,t62009)])
theorem t31726_ok : checkTreeNode 11 72 8 [0,1,0,0,7,4,6,0,2,3] [] [] t31726 = true := by
  dsimp only [t31726, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t62005_ok,t62006_ok,t62007_ok,t62008_ok,t62009_ok]
  decide +kernel
def t31725 : CertTree := (.branch false t62000 [(0,t62001),(2,t62002),(4,t62003),(7,t62004)])
theorem t31725_ok : checkTreeNode 11 72 8 [0,1,0,7,0,4,6,0,2,3] [] [] t31725 = true := by
  dsimp only [t31725, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t62000_ok,t62001_ok,t62002_ok,t62003_ok,t62004_ok]
  decide +kernel
def t31724 : CertTree := (.dual 100 [(1,p 0x54a41c520c4cf18830c4109),(1,p 0x54a41c520c3cd14830a4109),(10,p 0x54a41c4a0c3cd1083084107),(31,p 0x5884205)] [])
theorem t31724_ok : checkTreeNode 11 72 8 [0,1,7,0,0,4,6,0,2,3] [] [] t31724 = true := by
  decide +kernel
def t31723 : CertTree := (.advance 0 2 t61999)
theorem t31723_ok : checkTreeNode 11 72 8 [7,1,0,0,0,4,6,0,2,3] [] [] t31723 = true := by
  dsimp only [t31723, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t61999_ok]
  decide +kernel
def t31722 : CertTree := (.dual 30 [(1,p 0xa94838a41889e68a310b),(2,p 0xa94838841879a5883109),(2,p 0xa4206963863107),(1,p 0x5884205),(9,p 0x3)] [])
theorem t31722_ok : checkTreeNode 11 72 8 [0,1,0,0,0,4,6,0,2,3] [7] [] t31722 = true := by
  decide +kernel
def t31721 : CertTree := (.dual 10003 [(417,p 0x2a51cc24e51e68c3109),(1666,p 0xf1ce6163863107),(417,p 0x1ce7163863105),(1250,p 0x1ce7084205)] [])
theorem t31721_ok : checkTreeNode 11 72 8 [0,1,0,0,6,4,0,7,2,3] [] [] t31721 = true := by
  decide +kernel
def t31720 : CertTree := (.branch false t61994 [(0,t61995),(2,t61996),(3,t61997),(7,t61998)])
theorem t31720_ok : checkTreeNode 11 72 8 [0,1,0,0,6,4,7,0,2,3] [] [] t31720 = true := by
  dsimp only [t31720, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t61994_ok,t61995_ok,t61996_ok,t61997_ok,t61998_ok]
  decide +kernel
def t31719 : CertTree := (.branch false t61989 [(0,t61990),(2,t61991),(6,t61992),(7,t61993)])
theorem t31719_ok : checkTreeNode 11 72 8 [0,1,0,7,6,4,0,0,2,3] [] [] t31719 = true := by
  dsimp only [t31719, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t61989_ok,t61990_ok,t61991_ok,t61992_ok,t61993_ok]
  decide +kernel
def t31718 : CertTree := (.advance 1 3 t61988)
theorem t31718_ok : checkTreeNode 11 72 8 [0,1,7,0,6,4,0,0,2,3] [] [] t31718 = true := by
  dsimp only [t31718, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t61988_ok]
  decide +kernel
def t31717 : CertTree := (.advance 0 2 t61987)
theorem t31717_ok : checkTreeNode 11 72 8 [7,1,0,0,6,4,0,0,2,3] [] [] t31717 = true := by
  dsimp only [t31717, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t61987_ok]
  decide +kernel
def t31716 : CertTree := (.dual 30 [(1,p 0xaaa51cc20e51e68a310b),(2,p 0xaaa41cc1ce51a5883109),(2,p 0x54f1ce6163863107),(1,p 0x1ce7084205),(9,p 0x3)] [])
theorem t31716_ok : checkTreeNode 11 72 8 [0,1,0,0,6,4,0,0,2,3] [7] [] t31716 = true := by
  decide +kernel
def t31715 : CertTree := (.branch false t61982 [(0,t61983),(2,t61984),(4,t61985),(6,t61986)])
theorem t31715_ok : checkTreeNode 11 72 8 [0,1,0,6,0,4,0,7,2,3] [] [] t31715 = true := by
  dsimp only [t31715, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t61982_ok,t61983_ok,t61984_ok,t61985_ok,t61986_ok]
  decide +kernel
def t31714 : CertTree := (.branch false t61977 [(0,t61978),(2,t61979),(4,t61980),(7,t61981)])
theorem t31714_ok : checkTreeNode 11 72 8 [0,1,0,6,0,4,7,0,2,3] [] [] t31714 = true := by
  dsimp only [t31714, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t61977_ok,t61978_ok,t61979_ok,t61980_ok,t61981_ok]
  decide +kernel
def t31713 : CertTree := (.branch false t61972 [(0,t61973),(2,t61974),(6,t61975),(7,t61976)])
theorem t31713_ok : checkTreeNode 11 72 8 [0,1,0,6,7,4,0,0,2,3] [] [] t31713 = true := by
  dsimp only [t31713, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t61972_ok,t61973_ok,t61974_ok,t61975_ok,t61976_ok]
  decide +kernel
def t31712 : CertTree := (.dual 3 [(1,p 0x153c739868a5207)] [])
theorem t31712_ok : checkTreeNode 11 72 8 [0,1,7,6,0,4,0,0,2,3] [] [] t31712 = true := by
  decide +kernel
def t31711 : CertTree := (.advance 0 2 t61971)
theorem t31711_ok : checkTreeNode 11 72 8 [7,1,0,6,0,4,0,0,2,3] [] [] t31711 = true := by
  dsimp only [t31711, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t61971_ok]
  decide +kernel
def t31710 : CertTree := (.dual 30 [(1,p 0xaaa51cc44729068a310b),(2,p 0xaaa41cc3c62905883109),(2,p 0xa9e39cc3452903863107),(1,p 0x1ce70a5285),(9,p 0x3)] [])
theorem t31710_ok : checkTreeNode 11 72 8 [0,1,0,6,0,4,0,0,2,3] [7] [] t31710 = true := by
  decide +kernel
def t31709 : CertTree := (.branch false t61965 [(0,t61966),(3,t61967),(4,t61968),(6,t61969),(7,t61970)])
theorem t31709_ok : checkTreeNode 11 72 8 [0,1,6,0,0,4,0,0,2,3] [] [] t31709 = true := by
  dsimp only [t31709, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t61965_ok,t61966_ok,t61967_ok,t61968_ok,t61969_ok,t61970_ok]
  decide +kernel
def t13309 : CertTree := (.dual 30 [(1,p 0x1529072a89e68a310b),(2,p 0x1529072279a5883109),(2,p 0x29081e6963863107),(1,p 0x1a5884205),(9,p 0x3)] [])
theorem t13309_ok : checkTreeNode 11 72 7 [0,1,0,0,0,0,4,0,2,3] [6] [] t13309 = true := by
  decide +kernel
def t13308 : CertTree := (.dual 9 [(1,p 0x54939869a4883107),(2,p 0x739c6923863105),(1,p 0x5884205)] [])
theorem t13308_ok : checkTreeNode 11 72 7 [0,1,0,0,0,4,0,6,2,3] [] [] t13308 = true := by
  decide +kernel
def t13307 : CertTree := (.branch false t31722 [(0,t31723),(2,t31724),(3,t31725),(4,t31726),(7,t31727)])
theorem t13307_ok : checkTreeNode 11 72 7 [0,1,0,0,0,4,6,0,2,3] [] [] t13307 = true := by
  dsimp only [t13307, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t31722_ok,t31723_ok,t31724_ok,t31725_ok,t31726_ok,t31727_ok]
  decide +kernel
def t13306 : CertTree := (.branch false t31716 [(0,t31717),(2,t31718),(3,t31719),(6,t31720),(7,t31721)])
theorem t13306_ok : checkTreeNode 11 72 7 [0,1,0,0,6,4,0,0,2,3] [] [] t13306 = true := by
  dsimp only [t13306, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t31716_ok,t31717_ok,t31718_ok,t31719_ok,t31720_ok,t31721_ok]
  decide +kernel
def t13305 : CertTree := (.branch false t31710 [(0,t31711),(2,t31712),(4,t31713),(6,t31714),(7,t31715)])
theorem t13305_ok : checkTreeNode 11 72 7 [0,1,0,6,0,4,0,0,2,3] [] [] t13305 = true := by
  dsimp only [t13305, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t31710_ok,t31711_ok,t31712_ok,t31713_ok,t31714_ok,t31715_ok]
  decide +kernel
def t13304 : CertTree := (.advance 1 3 t31709)
theorem t13304_ok : checkTreeNode 11 72 7 [0,1,6,0,0,4,0,0,2,3] [] [] t13304 = true := by
  dsimp only [t13304, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t31709_ok]
  decide +kernel
end Pure11L72
