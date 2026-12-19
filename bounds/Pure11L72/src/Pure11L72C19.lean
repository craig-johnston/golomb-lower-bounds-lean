import Pure11L72C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000

namespace Pure11L72
open LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge
open LeapsInBounds.Golomb
def t177517 : CertTree := (.dual 7 [(1,p 0xd1883121882)] [])
theorem t177517_ok : checkTreeNode 11 72 12 [4,0,1,0,6,3,11,8,2,5] [] [] t177517 = true := by
  decide +kernel
def t177516 : CertTree := (.dual 10005 [(556,p 0x54a39851ca1ce41a3082),(555,p 0x1e39cc1ce50e1882),(556,p 0xf1ce60e1882)] [])
theorem t177516_ok : checkTreeNode 11 72 12 [4,0,1,11,6,3,0,8,2,5] [] [] t177516 = true := by
  decide +kernel
def t177515 : CertTree := (.conflictDup 0 2 7 10)
theorem t177515_ok : checkTreeNode 11 72 12 [4,11,1,0,6,3,0,8,2,5] [] [] t177515 = true := by
  decide +kernel
def t177514 : CertTree := (.dual 30 [(1,p 0x1528e610728f1883162882),(2,p 0x1520e60e728d1483122082),(2,p 0x1e39cc14840e1882),(1,p 0x39ce10840a1082)] [])
theorem t177514_ok : checkTreeNode 11 72 12 [4,0,1,0,6,3,0,8,2,5] [11] [] t177514 = true := by
  decide +kernel
def t143296 : CertTree := (.conflictDup 5 7 7 10)
theorem t143296_ok : checkTreeNode 11 72 11 [5,0,1,0,8,3,10,7,2,4] [] [] t143296 = true := by
  decide +kernel
def t143295 : CertTree := (.conflictDup 2 4 4 6)
theorem t143295_ok : checkTreeNode 11 72 11 [5,0,1,10,8,3,0,7,2,4] [] [] t143295 = true := by
  decide +kernel
def t143294 : CertTree := (.conflictDup 1 3 4 6)
theorem t143294_ok : checkTreeNode 11 72 11 [5,10,1,0,8,3,0,7,2,4] [] [] t143294 = true := by
  decide +kernel
def t143293 : CertTree := (.dual 30 [(1,p 0x1528e610728f1883162882),(2,p 0x1520e60e728d1483122082),(2,p 0x1e39cc14840e1882),(1,p 0x39ce10840a1082)] [])
theorem t143293_ok : checkTreeNode 11 72 11 [5,0,1,0,8,3,0,7,2,4] [10] [] t143293 = true := by
  decide +kernel
def t143292 : CertTree := (.conflictDup 5 7 7 10)
theorem t143292_ok : checkTreeNode 11 72 11 [4,0,1,0,9,3,10,6,2,5] [] [] t143292 = true := by
  decide +kernel
def t143291 : CertTree := (.dual 10002 [(833,p 0x1524e6122082),(834,p 0x1320e6122082)] [])
theorem t143291_ok : checkTreeNode 11 72 11 [4,0,1,10,9,3,0,6,2,5] [] [] t143291 = true := by
  decide +kernel
def t143290 : CertTree := (.dual 1 [(1,p 0x739c2108)] [])
theorem t143290_ok : checkTreeNode 11 72 11 [4,10,1,0,9,3,0,6,2,5] [] [] t143290 = true := by
  decide +kernel
def t143289 : CertTree := (.dual 30 [(1,p 0x1528e610728f1883162882),(2,p 0x1520e60e728d1483122082),(2,p 0x1e39cc14840e1882),(1,p 0x39ce10840a1082)] [])
theorem t143289_ok : checkTreeNode 11 72 11 [4,0,1,0,9,3,0,6,2,5] [10] [] t143289 = true := by
  decide +kernel
def t143288 : CertTree := (.branch false t177514 [(1,t177515),(3,t177516),(6,t177517)])
theorem t143288_ok : checkTreeNode 11 72 11 [4,0,1,0,6,3,0,8,2,5] [] [] t143288 = true := by
  dsimp only [t143288, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t177514_ok,t177515_ok,t177516_ok,t177517_ok]
  decide +kernel
def t143287 : CertTree := (.conflictDup 4 7 7 10)
theorem t143287_ok : checkTreeNode 11 72 11 [4,0,1,0,6,3,8,10,2,5] [] [] t143287 = true := by
  decide +kernel
def t143286 : CertTree := (.conflictDup 2 4 5 7)
theorem t143286_ok : checkTreeNode 11 72 11 [4,0,1,10,6,3,8,0,2,5] [] [] t143286 = true := by
  decide +kernel
def t143285 : CertTree := (.conflictDup 1 3 5 7)
theorem t143285_ok : checkTreeNode 11 72 11 [4,10,1,0,6,3,8,0,2,5] [] [] t143285 = true := by
  decide +kernel
def t143284 : CertTree := (.dual 30 [(1,p 0x2a520e290610828f1883162882),(2,p 0x15290710830d1483122082),(2,p 0x521014840e1882),(1,p 0x10840a1082)] [])
theorem t143284_ok : checkTreeNode 11 72 11 [4,0,1,0,6,3,8,0,2,5] [10] [] t143284 = true := by
  decide +kernel
def t103928 : CertTree := (.branch false t143293 [(1,t143294),(3,t143295),(6,t143296)])
theorem t103928_ok : checkTreeNode 11 72 10 [5,0,1,0,8,3,0,7,2,4] [] [] t103928 = true := by
  dsimp only [t103928, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t143293_ok,t143294_ok,t143295_ok,t143296_ok]
  decide +kernel
def t103927 : CertTree := (.conflictDup 4 6 7 9)
theorem t103927_ok : checkTreeNode 11 72 10 [5,0,1,0,8,3,7,9,2,4] [] [] t103927 = true := by
  decide +kernel
def t103926 : CertTree := (.conflictDup 2 4 5 7)
theorem t103926_ok : checkTreeNode 11 72 10 [5,0,1,9,8,3,7,0,2,4] [] [] t103926 = true := by
  decide +kernel
def t103925 : CertTree := (.conflictDup 1 3 5 7)
theorem t103925_ok : checkTreeNode 11 72 10 [5,9,1,0,8,3,7,0,2,4] [] [] t103925 = true := by
  decide +kernel
def t103924 : CertTree := (.dual 30 [(1,p 0x2a520e290610828f1883162882),(2,p 0x15290710830d1483122082),(2,p 0x521014840e1882),(1,p 0x10840a1082)] [])
theorem t103924_ok : checkTreeNode 11 72 10 [5,0,1,0,8,3,7,0,2,4] [9] [] t103924 = true := by
  decide +kernel
def t103923 : CertTree := (.conflictDup 5 7 7 9)
theorem t103923_ok : checkTreeNode 11 72 10 [5,0,1,0,7,3,8,9,2,4] [] [] t103923 = true := by
  decide +kernel
def t103922 : CertTree := (.conflictDup 2 4 4 6)
theorem t103922_ok : checkTreeNode 11 72 10 [5,0,1,9,7,3,8,0,2,4] [] [] t103922 = true := by
  decide +kernel
def t103921 : CertTree := (.conflictDup 1 3 4 6)
theorem t103921_ok : checkTreeNode 11 72 10 [5,9,1,0,7,3,8,0,2,4] [] [] t103921 = true := by
  decide +kernel
def t103920 : CertTree := (.dual 30 [(1,p 0x2a520e290610828f1883162882),(2,p 0x15290710830d1483122082),(2,p 0x521014840e1882),(1,p 0x10840a1082)] [])
theorem t103920_ok : checkTreeNode 11 72 10 [5,0,1,0,7,3,8,0,2,4] [9] [] t103920 = true := by
  decide +kernel
def t103919 : CertTree := (.dual 10003 [(556,p 0x1528e61a314818a3122082),(1111,p 0x1320e61a314818a3122082)] [])
theorem t103919_ok : checkTreeNode 11 72 10 [5,0,1,7,0,3,0,9,2,4] [] [] t103919 = true := by
  decide +kernel
def t103918 : CertTree := (.dual 25 [(1,p 0x2a520e29061e39481ca31a2082),(2,p 0x2a520e25061e314818a3122082)] [])
theorem t103918_ok : checkTreeNode 11 72 10 [5,0,1,7,0,3,9,0,2,4] [] [] t103918 = true := by
  decide +kernel
def t103917 : CertTree := (.dual 30 [(1,p 0x1554a39841ca1ce4162882),(2,p 0xaaa41cc1ce5122082),(2,p 0x54f1ce60e1882),(1,p 0x1ce70a1082)] [])
theorem t103917_ok : checkTreeNode 11 72 10 [5,0,1,7,9,3,0,0,2,4] [] [] t103917 = true := by
  decide +kernel
def t103916 : CertTree := (.dual 2 [(1,p 0x133c7398314a)] [])
theorem t103916_ok : checkTreeNode 11 72 10 [5,9,1,7,0,3,0,0,2,4] [] [] t103916 = true := by
  decide +kernel
def t103915 : CertTree := (.dual 30 [(1,p 0x55528e622394818a3162882),(2,p 0x55520e61e314814a3122082),(2,p 0x2a78e730d14a40e1882),(1,p 0x39ce14a50a1082)] [])
theorem t103915_ok : checkTreeNode 11 72 10 [5,0,1,7,0,3,0,0,2,4] [9] [] t103915 = true := by
  decide +kernel
def t103914 : CertTree := (.dual 30 [(1,p 0x44f1883162882),(2,p 0x3cd1483122082),(2,p 0xd14840e1882),(1,p 0xb10840a1082)] [])
theorem t103914_ok : checkTreeNode 11 72 10 [4,0,1,0,0,3,9,6,2,5] [] [] t103914 = true := by
  decide +kernel
def t103913 : CertTree := (.branch false t143289 [(1,t143290),(3,t143291),(6,t143292)])
theorem t103913_ok : checkTreeNode 11 72 10 [4,0,1,0,9,3,0,6,2,5] [] [] t103913 = true := by
  dsimp only [t103913, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t143289_ok,t143290_ok,t143291_ok,t143292_ok]
  decide +kernel
def t103912 : CertTree := (.dual 10000 [(1176,p 0x1524e61e314818a3122082),(589,p 0x39ce18a50e1882),(294,p 0x62941884)] [])
theorem t103912_ok : checkTreeNode 11 72 10 [4,0,1,9,0,3,0,6,2,5] [] [] t103912 = true := by
  decide +kernel
def t103911 : CertTree := (.conflictDup 0 2 7 10)
theorem t103911_ok : checkTreeNode 11 72 10 [4,9,1,0,0,3,0,6,2,5] [] [] t103911 = true := by
  decide +kernel
def t103910 : CertTree := (.dual 30 [(1,p 0x2a51cc44f1883162882),(2,p 0x2a41cc3cd1483122082),(2,p 0x78e730d14840e1882),(1,p 0xe738b10840a1082)] [])
theorem t103910_ok : checkTreeNode 11 72 10 [4,0,1,0,0,3,0,6,2,5] [9] [] t103910 = true := by
  decide +kernel
def t103909 : CertTree := (.advance 7 9 t143288)
theorem t103909_ok : checkTreeNode 11 72 10 [4,0,1,0,6,3,0,8,2,5] [] [] t103909 = true := by
  dsimp only [t103909, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t143288_ok]
  decide +kernel
def t103908 : CertTree := (.branch false t143284 [(1,t143285),(3,t143286),(7,t143287)])
theorem t103908_ok : checkTreeNode 11 72 10 [4,0,1,0,6,3,8,0,2,5] [] [] t103908 = true := by
  dsimp only [t103908, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t143284_ok,t143285_ok,t143286_ok,t143287_ok]
  decide +kernel
def t64897 : CertTree := (.dual 30 [(1,p 0x44f1883162882),(2,p 0x3cd1483122082),(2,p 0xd14840e1882),(1,p 0xb10840a1082)] [])
theorem t64897_ok : checkTreeNode 11 72 9 [5,0,1,0,0,3,8,7,2,4] [] [] t64897 = true := by
  decide +kernel
def t64896 : CertTree := (.advance 7 9 t103928)
theorem t64896_ok : checkTreeNode 11 72 9 [5,0,1,0,8,3,0,7,2,4] [] [] t64896 = true := by
  dsimp only [t64896, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t103928_ok]
  decide +kernel
def t64895 : CertTree := (.conflictDup 2 4 7 9)
theorem t64895_ok : checkTreeNode 11 72 9 [5,0,1,8,0,3,0,7,2,4] [] [] t64895 = true := by
  decide +kernel
def t64894 : CertTree := (.conflictDup 0 2 7 10)
theorem t64894_ok : checkTreeNode 11 72 9 [5,8,1,0,0,3,0,7,2,4] [] [] t64894 = true := by
  decide +kernel
def t64893 : CertTree := (.dual 30 [(1,p 0x2a51cc44f1883162882),(2,p 0x2a41cc3cd1483122082),(2,p 0x78e730d14840e1882),(1,p 0xe738b10840a1082)] [])
theorem t64893_ok : checkTreeNode 11 72 9 [5,0,1,0,0,3,0,7,2,4] [8] [] t64893 = true := by
  decide +kernel
def t64892 : CertTree := (.conflictDup 5 7 7 9)
theorem t64892_ok : checkTreeNode 11 72 9 [5,0,1,0,0,3,7,8,2,4] [] [] t64892 = true := by
  decide +kernel
def t64891 : CertTree := (.branch false t103924 [(1,t103925),(3,t103926),(7,t103927)])
theorem t64891_ok : checkTreeNode 11 72 9 [5,0,1,0,8,3,7,0,2,4] [] [] t64891 = true := by
  dsimp only [t64891, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t103924_ok,t103925_ok,t103926_ok,t103927_ok]
  decide +kernel
def t64890 : CertTree := (.dual 50 [(2,p 0x2a520e29061e39481ca31a2082),(4,p 0x2a520e25061e314818a3122082),(5,p 0x1884)] [])
theorem t64890_ok : checkTreeNode 11 72 9 [5,0,1,8,0,3,7,0,2,4] [] [] t64890 = true := by
  decide +kernel
def t64889 : CertTree := (.dual 2 [(1,p 0x94206922106)] [])
theorem t64889_ok : checkTreeNode 11 72 9 [5,8,1,0,0,3,7,0,2,4] [] [] t64889 = true := by
  decide +kernel
def t64888 : CertTree := (.dual 30 [(1,p 0x54a41c520c44f1883162882),(2,p 0x54a41c420c3cd1483122082),(2,p 0x14840d14840e1882),(1,p 0xb10840a1082)] [])
theorem t64888_ok : checkTreeNode 11 72 9 [5,0,1,0,0,3,7,0,2,4] [8] [] t64888 = true := by
  decide +kernel
def t64887 : CertTree := (.conflictDup 4 6 7 9)
theorem t64887_ok : checkTreeNode 11 72 9 [5,0,1,0,7,3,0,8,2,4] [] [] t64887 = true := by
  decide +kernel
def t64886 : CertTree := (.branch false t103920 [(1,t103921),(3,t103922),(7,t103923)])
theorem t64886_ok : checkTreeNode 11 72 9 [5,0,1,0,7,3,8,0,2,4] [] [] t64886 = true := by
  dsimp only [t64886, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t103920_ok,t103921_ok,t103922_ok,t103923_ok]
  decide +kernel
def t64885 : CertTree := (.dual 30 [(1,p 0x1554a39841ca1ce4162882),(2,p 0xaaa41cc1ce5122082),(2,p 0x54f1ce60e1882),(1,p 0x1ce70a1082)] [])
theorem t64885_ok : checkTreeNode 11 72 9 [5,0,1,8,7,3,0,0,2,4] [] [] t64885 = true := by
  decide +kernel
def t64884 : CertTree := (.dual 2 [(1,p 0x4cf1ce6122106)] [])
theorem t64884_ok : checkTreeNode 11 72 9 [5,8,1,0,7,3,0,0,2,4] [] [] t64884 = true := by
  decide +kernel
def t64883 : CertTree := (.dual 30 [(1,p 0x55528e610728f1883162882),(2,p 0x55520e60e728d1483122082),(2,p 0xa9e39cc14840e1882),(1,p 0x39ce10840a1082)] [])
theorem t64883_ok : checkTreeNode 11 72 9 [5,0,1,0,7,3,0,0,2,4] [8] [] t64883 = true := by
  decide +kernel
def t64882 : CertTree := (.branch false t103915 [(1,t103916),(4,t103917),(6,t103918),(7,t103919)])
theorem t64882_ok : checkTreeNode 11 72 9 [5,0,1,7,0,3,0,0,2,4] [] [] t64882 = true := by
  dsimp only [t64882, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t103915_ok,t103916_ok,t103917_ok,t103918_ok,t103919_ok]
  decide +kernel
def t64881 : CertTree := (.branch false t103910 [(1,t103911),(3,t103912),(4,t103913),(6,t103914)])
theorem t64881_ok : checkTreeNode 11 72 9 [4,0,1,0,0,3,0,6,2,5] [] [] t64881 = true := by
  dsimp only [t64881, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t103910_ok,t103911_ok,t103912_ok,t103913_ok,t103914_ok]
  decide +kernel
def t64880 : CertTree := (.dual 30 [(1,p 0x44f1883162882),(2,p 0x3cd1483122082),(2,p 0xd14840e1882),(1,p 0xb10840a1082)] [])
theorem t64880_ok : checkTreeNode 11 72 9 [4,0,1,0,0,3,6,8,2,5] [] [] t64880 = true := by
  decide +kernel
def t64879 : CertTree := (.dual 11 [(1,p 0x2a520e290612828f1c83162082),(2,p 0x1884)] [])
theorem t64879_ok : checkTreeNode 11 72 9 [4,0,1,0,8,3,6,0,2,5] [] [] t64879 = true := by
  decide +kernel
def t64878 : CertTree := (.conflictDup 2 4 5 7)
theorem t64878_ok : checkTreeNode 11 72 9 [4,0,1,8,0,3,6,0,2,5] [] [] t64878 = true := by
  decide +kernel
def t64877 : CertTree := (.conflictDup 1 3 5 7)
theorem t64877_ok : checkTreeNode 11 72 9 [4,8,1,0,0,3,6,0,2,5] [] [] t64877 = true := by
  decide +kernel
def t64876 : CertTree := (.dual 30 [(1,p 0x54a41c520c44f1883162882),(2,p 0x54a41c420c3cd1483122082),(2,p 0x14840d14840e1882),(1,p 0xb10840a1082)] [])
theorem t64876_ok : checkTreeNode 11 72 9 [4,0,1,0,0,3,6,0,2,5] [8] [] t64876 = true := by
  decide +kernel
def t64875 : CertTree := (.advance 4 6 t103909)
theorem t64875_ok : checkTreeNode 11 72 9 [4,0,1,0,6,3,0,8,2,5] [] [] t64875 = true := by
  dsimp only [t64875, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t103909_ok]
  decide +kernel
def t64874 : CertTree := (.advance 4 6 t103908)
theorem t64874_ok : checkTreeNode 11 72 9 [4,0,1,0,6,3,8,0,2,5] [] [] t64874 = true := by
  dsimp only [t64874, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t103908_ok]
  decide +kernel
def t64873 : CertTree := (.conflictDup 2 4 4 6)
theorem t64873_ok : checkTreeNode 11 72 9 [4,0,1,8,6,3,0,0,2,5] [] [] t64873 = true := by
  decide +kernel
def t64872 : CertTree := (.conflictDup 1 3 4 6)
theorem t64872_ok : checkTreeNode 11 72 9 [4,8,1,0,6,3,0,0,2,5] [] [] t64872 = true := by
  decide +kernel
def t64871 : CertTree := (.dual 30 [(1,p 0x55528e610728f1883162882),(2,p 0x55520e60e728d1483122082),(2,p 0xa9e39cc14840e1882),(1,p 0x39ce10840a1082)] [])
theorem t64871_ok : checkTreeNode 11 72 9 [4,0,1,0,6,3,0,0,2,5] [8] [] t64871 = true := by
  decide +kernel
def t33949 : CertTree := (.branch false t64893 [(1,t64894),(3,t64895),(4,t64896),(6,t64897)])
theorem t33949_ok : checkTreeNode 11 72 8 [5,0,1,0,0,3,0,7,2,4] [] [] t33949 = true := by
  dsimp only [t33949, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t64893_ok,t64894_ok,t64895_ok,t64896_ok,t64897_ok]
  decide +kernel
def t33948 : CertTree := (.branch false t64888 [(1,t64889),(3,t64890),(4,t64891),(7,t64892)])
theorem t33948_ok : checkTreeNode 11 72 8 [5,0,1,0,0,3,7,0,2,4] [] [] t33948 = true := by
  dsimp only [t33948, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t64888_ok,t64889_ok,t64890_ok,t64891_ok,t64892_ok]
  decide +kernel
def t33947 : CertTree := (.branch false t64883 [(1,t64884),(3,t64885),(6,t64886),(7,t64887)])
theorem t33947_ok : checkTreeNode 11 72 8 [5,0,1,0,7,3,0,0,2,4] [] [] t33947 = true := by
  dsimp only [t33947, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t64883_ok,t64884_ok,t64885_ok,t64886_ok,t64887_ok]
  decide +kernel
def t33946 : CertTree := (.advance 2 4 t64882)
theorem t33946_ok : checkTreeNode 11 72 8 [5,0,1,7,0,3,0,0,2,4] [] [] t33946 = true := by
  dsimp only [t33946, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t64882_ok]
  decide +kernel
def t33945 : CertTree := (.dual 10000 [(3333,p 0x153c73986922106),(1667,p 0x3c73986922106)] [])
theorem t33945_ok : checkTreeNode 11 72 8 [5,7,1,0,0,3,0,0,2,4] [] [] t33945 = true := by
  decide +kernel
def t33944 : CertTree := (.dual 30 [(1,p 0xaaa51cc44f1883162882),(2,p 0xaaa41cc3cd1483122082),(2,p 0x2a78e730d14840e1882),(1,p 0xe738b10840a1082)] [])
theorem t33944_ok : checkTreeNode 11 72 8 [5,0,1,0,0,3,0,0,2,4] [7] [] t33944 = true := by
  decide +kernel
def t33943 : CertTree := (.advance 7 9 t64881)
theorem t33943_ok : checkTreeNode 11 72 8 [4,0,1,0,0,3,0,6,2,5] [] [] t33943 = true := by
  dsimp only [t33943, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t64881_ok]
  decide +kernel
def t33942 : CertTree := (.branch false t64876 [(1,t64877),(3,t64878),(4,t64879),(7,t64880)])
theorem t33942_ok : checkTreeNode 11 72 8 [4,0,1,0,0,3,6,0,2,5] [] [] t33942 = true := by
  dsimp only [t33942, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t64876_ok,t64877_ok,t64878_ok,t64879_ok,t64880_ok]
  decide +kernel
def t33941 : CertTree := (.branch false t64871 [(1,t64872),(3,t64873),(6,t64874),(7,t64875)])
theorem t33941_ok : checkTreeNode 11 72 8 [4,0,1,0,6,3,0,0,2,5] [] [] t33941 = true := by
  dsimp only [t33941, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t64871_ok,t64872_ok,t64873_ok,t64874_ok,t64875_ok]
  decide +kernel
def t15032 : CertTree := (.branch false t33944 [(1,t33945),(3,t33946),(4,t33947),(6,t33948),(7,t33949)])
theorem t15032_ok : checkTreeNode 11 72 7 [5,0,1,0,0,3,0,0,2,4] [] [] t15032 = true := by
  dsimp only [t15032, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t33944_ok,t33945_ok,t33946_ok,t33947_ok,t33948_ok,t33949_ok]
  decide +kernel
def t15031 : CertTree := (.advance 8 10 t33943)
theorem t15031_ok : checkTreeNode 11 72 7 [4,0,1,0,0,3,0,6,2,5] [] [] t15031 = true := by
  dsimp only [t15031, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t33943_ok]
  decide +kernel
def t15030 : CertTree := (.advance 8 10 t33942)
theorem t15030_ok : checkTreeNode 11 72 7 [4,0,1,0,0,3,6,0,2,5] [] [] t15030 = true := by
  dsimp only [t15030, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t33942_ok]
  decide +kernel
def t15029 : CertTree := (.advance 8 10 t33941)
theorem t15029_ok : checkTreeNode 11 72 7 [4,0,1,0,6,3,0,0,2,5] [] [] t15029 = true := by
  dsimp only [t15029, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t33941_ok]
  decide +kernel
def t15028 : CertTree := (.conflictDup 2 4 8 10)
theorem t15028_ok : checkTreeNode 11 72 7 [4,0,1,6,0,3,0,0,2,5] [] [] t15028 = true := by
  decide +kernel
def t15027 : CertTree := (.conflictDup 1 3 8 10)
theorem t15027_ok : checkTreeNode 11 72 7 [4,6,1,0,0,3,0,0,2,5] [] [] t15027 = true := by
  decide +kernel
def t15026 : CertTree := (.dual 30 [(1,p 0xaaa51cc44f1883162882),(2,p 0xaaa41cc3cd1483122082),(2,p 0x2a78e730d14840e1882),(1,p 0xe738b10840a1082)] [])
theorem t15026_ok : checkTreeNode 11 72 7 [4,0,1,0,0,3,0,0,2,5] [6] [] t15026 = true := by
  decide +kernel
def t15025 : CertTree := (.conflictDup 5 7 8 10)
theorem t15025_ok : checkTreeNode 11 72 7 [4,0,1,0,0,3,5,0,2,6] [] [] t15025 = true := by
  decide +kernel
def t15024 : CertTree := (.conflictDup 5 7 7 9)
theorem t15024_ok : checkTreeNode 11 72 7 [4,0,1,0,0,3,5,6,2,0] [] [] t15024 = true := by
  decide +kernel
def t15023 : CertTree := (.dual 9998 [(385,p 0x1529492a520e290614828f1c831a3082),(384,p 0x1529492a520e290614828f1c83162882),(769,p 0x2a529221080e1882)] [])
theorem t15023_ok : checkTreeNode 11 72 7 [4,0,1,0,6,3,5,0,2,0] [] [] t15023 = true := by
  decide +kernel
def t15022 : CertTree := (.dual 30 [(1,p 0x1529492a520e290622394818a3162882),(2,p 0x1529492a520e21061e314814a3122082),(2,p 0x15294914840d14a40e1882),(1,p 0x2a529214a50a1082),(9,p 0x5294)] [])
theorem t15022_ok : checkTreeNode 11 72 7 [4,0,1,6,0,3,5,0,2,0] [] [] t15022 = true := by
  decide +kernel
def t15021 : CertTree := (.dual 4 [(1,p 0x54a524992838f2c420c2104),(2,p 0x5294)] [])
theorem t15021_ok : checkTreeNode 11 72 7 [4,6,1,0,0,3,5,0,2,0] [] [] t15021 = true := by
  decide +kernel
def t15020 : CertTree := (.dual 30 [(1,p 0x2a529254a41c520c44f1883162882),(2,p 0x2a529254a41c420c3cd1483122082),(2,p 0x15294914840d14840e1882),(1,p 0xa94a48b10840a1082),(9,p 0x5294)] [])
theorem t15020_ok : checkTreeNode 11 72 7 [4,0,1,0,0,3,5,0,2,0] [6] [] t15020 = true := by
  decide +kernel
def t15019 : CertTree := (.conflictDup 4 6 8 10)
theorem t15019_ok : checkTreeNode 11 72 7 [4,0,1,0,5,3,0,0,2,6] [] [] t15019 = true := by
  decide +kernel
def t15018 : CertTree := (.conflictDup 4 6 7 9)
theorem t15018_ok : checkTreeNode 11 72 7 [4,0,1,0,5,3,0,6,2,0] [] [] t15018 = true := by
  decide +kernel
def t15017 : CertTree := (.dual 9998 [(385,p 0x1529492a520e290614828f1c831a3082),(384,p 0x1529492a520e290614828f1c83162882),(769,p 0x2a529221080e1882)] [])
theorem t15017_ok : checkTreeNode 11 72 7 [4,0,1,0,5,3,6,0,2,0] [] [] t15017 = true := by
  decide +kernel
def t15016 : CertTree := (.dual 30 [(1,p 0xa94a49554a39841ca1ce4162882),(2,p 0x54a524aaa41cc1ce5122082),(2,p 0x2a529254f1ce60e1882),(1,p 0x2a52921ce70a1082),(9,p 0x5294)] [])
theorem t15016_ok : checkTreeNode 11 72 7 [4,0,1,6,5,3,0,0,2,0] [] [] t15016 = true := by
  decide +kernel
def t15015 : CertTree := (.dual 20 [(2,p 0x1529492a98e730739458a41852082102),(2,p 0xa94a4933c73982108),(3,p 0x2a52924c739c2108),(1,p 0xa94a48739c2108),(2,p 0xa52839ce)] [])
theorem t15015_ok : checkTreeNode 11 72 7 [4,6,1,0,5,3,0,0,2,0] [] [] t15015 = true := by
  decide +kernel
def t15014 : CertTree := (.dual 30 [(1,p 0x2a529255528e610728f1883162882),(2,p 0x2a529255520e60e728d1483122082),(2,p 0x54a524a9e39cc14840e1882),(1,p 0x54a52439ce10840a1082),(9,p 0x5294)] [])
theorem t15014_ok : checkTreeNode 11 72 7 [4,0,1,0,5,3,0,0,2,0] [6] [] t15014 = true := by
  decide +kernel
def t5117 : CertTree := (.dual 10000 [(833,p 0x54a39889a3106249),(834,p 0x3c739869221061c7),(833,p 0x69221061c3)] [])
theorem t5117_ok : checkTreeNode 11 72 6 [0,0,1,0,0,3,0,5,2,4] [] [] t5117 = true := by
  decide +kernel
def t5116 : CertTree := (.dual 20 [(1,p 0xa94838a41899e3906349),(1,p 0xa94838a41879a3106249),(3,p 0x1c3),(9,p 0x3)] [])
theorem t5116_ok : checkTreeNode 11 72 6 [0,0,1,0,0,3,5,0,2,4] [] [] t5116 = true := by
  decide +kernel
def t5115 : CertTree := (.dual 10000 [(278,p 0xaaa51cc24e51e390634d),(555,p 0xaaa51cc24e51a3106349),(278,p 0x151ce71221061c7),(833,p 0x1c3),(4445,p 0x3)] [])
theorem t5115_ok : checkTreeNode 11 72 6 [0,0,1,0,5,3,0,0,2,4] [] [] t5115 = true := by
  decide +kernel
def t5114 : CertTree := (.conflictDup 2 4 8 10)
theorem t5114_ok : checkTreeNode 11 72 6 [0,0,1,5,0,3,0,0,2,4] [] [] t5114 = true := by
  decide +kernel
def t5113 : CertTree := (.conflictDup 1 3 8 10)
theorem t5113_ok : checkTreeNode 11 72 6 [0,5,1,0,0,3,0,0,2,4] [] [] t5113 = true := by
  decide +kernel
def t5112 : CertTree := (.advance 8 10 t15032)
theorem t5112_ok : checkTreeNode 11 72 6 [5,0,1,0,0,3,0,0,2,4] [] [] t5112 = true := by
  dsimp only [t5112, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t15032_ok]
  decide +kernel
def t5111 : CertTree := (.dual 30 [(1,p 0x1554a39889e31062cb),(2,p 0x1554839879a2906249),(2,p 0x54f1ce61a29081c7),(1,p 0x1ce7162108145),(9,p 0x3)] [])
theorem t5111_ok : checkTreeNode 11 72 6 [0,0,1,0,0,3,0,0,2,4] [5] [] t5111 = true := by
  decide +kernel
def t5110 : CertTree := (.branch false t15026 [(1,t15027),(3,t15028),(4,t15029),(6,t15030),(7,t15031)])
theorem t5110_ok : checkTreeNode 11 72 6 [4,0,1,0,0,3,0,0,2,5] [] [] t5110 = true := by
  dsimp only [t5110, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t15026_ok,t15027_ok,t15028_ok,t15029_ok,t15030_ok,t15031_ok]
  decide +kernel
def t5109 : CertTree := (.dual 10000 [(476,p 0x2a529229482a51cc4cd1883162082),(476,p 0x2a529229482a49cc3cd1883122082),(953,p 0xa94a48a52039ce34910830e1882),(2857,p 0x5294)] [])
theorem t5109_ok : checkTreeNode 11 72 6 [4,0,1,0,0,3,0,5,2,0] [] [] t5109 = true := by
  decide +kernel
def t5108 : CertTree := (.branch false t15020 [(1,t15021),(3,t15022),(4,t15023),(7,t15024),(9,t15025)])
theorem t5108_ok : checkTreeNode 11 72 6 [4,0,1,0,0,3,5,0,2,0] [] [] t5108 = true := by
  dsimp only [t5108, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t15020_ok,t15021_ok,t15022_ok,t15023_ok,t15024_ok,t15025_ok]
  decide +kernel
def t5107 : CertTree := (.branch false t15014 [(1,t15015),(3,t15016),(6,t15017),(7,t15018),(9,t15019)])
theorem t5107_ok : checkTreeNode 11 72 6 [4,0,1,0,5,3,0,0,2,0] [] [] t5107 = true := by
  dsimp only [t5107, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t15014_ok,t15015_ok,t15016_ok,t15017_ok,t15018_ok,t15019_ok]
  decide +kernel
def t5106 : CertTree := (.dual 10000 [(1207,p 0x2a529255324e61e314818a3122082),(172,p 0x2a529255320e61a314818a3122082),(173,p 0x1529492678e730d14a4122082),(172,p 0x2a529244f1ce60e1882)] [])
theorem t5106_ok : checkTreeNode 11 72 6 [4,0,1,5,0,3,0,0,2,0] [] [] t5106 = true := by
  decide +kernel
def t5105 : CertTree := (.dual 2 [(1,p 0xa94a4933c73986922106)] [])
theorem t5105_ok : checkTreeNode 11 72 6 [4,5,1,0,0,3,0,0,2,0] [] [] t5105 = true := by
  decide +kernel
def t5104 : CertTree := (.dual 30 [(1,p 0x54a524aaa51cc44f1883162882),(2,p 0x54a524aaa41cc3cd1483122082),(2,p 0x1529492a78e730d14840e1882),(1,p 0x1529490e738b10840a1082),(9,p 0x5294)] [])
theorem t5104_ok : checkTreeNode 11 72 6 [4,0,1,0,0,3,0,0,2,0] [5] [] t5104 = true := by
  decide +kernel
def t1343 : CertTree := (.branch false t5111 [(0,t5112),(1,t5113),(3,t5114),(4,t5115),(6,t5116),(7,t5117)])
theorem t1343_ok : checkTreeNode 11 72 5 [0,0,1,0,0,3,0,0,2,4] [] [] t1343 = true := by
  dsimp only [t1343, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t5111_ok,t5112_ok,t5113_ok,t5114_ok,t5115_ok,t5116_ok,t5117_ok]
  decide +kernel
def t1342 : CertTree := (.dual 10001 [(667,p 0x54a524529054a39899a3106249),(222,p 0x54a52452904c939869a3106249),(111,p 0x54a524529044839869a3106249),(222,p 0x54a524529044839869221061c7),(778,p 0xa94a48a52069221061c7),(2667,p 0x14a503)] [])
theorem t1342_ok : checkTreeNode 11 72 5 [0,0,1,0,0,3,0,4,2,0] [] [] t1342 = true := by
  decide +kernel
def t1341 : CertTree := (.dual 10002 [(256,p 0x54a524a94838a41899e390634b),(770,p 0x54a524a94838a41879a3106249),(256,p 0xa94a48842069221061c7),(513,p 0x54a524294a1c7),(3333,p 0x14a503)] [])
theorem t1341_ok : checkTreeNode 11 72 5 [0,0,1,0,0,3,4,0,2,0] [] [] t1341 = true := by
  decide +kernel
def t1340 : CertTree := (.dual 10000 [(714,p 0x54a524aaa51cc28e51e390634d),(715,p 0x54a5244a101c7),(3571,p 0x14a503)] [])
theorem t1340_ok : checkTreeNode 11 72 5 [0,0,1,0,4,3,0,0,2,0] [] [] t1340 = true := by
  decide +kernel
def t1339 : CertTree := (.dual 30 [(1,p 0x54a524aaa51cc44729031462cb),(2,p 0x54a524aaa41cc3c62902946249),(2,p 0x2a529254f1ce61a29481c7),(1,p 0xa94a48739c294a145),(9,p 0x14a503)] [])
theorem t1339_ok : checkTreeNode 11 72 5 [0,0,1,4,0,3,0,0,2,0] [] [] t1339 = true := by
  decide +kernel
def t1338 : CertTree := (.dual 16 [(1,p 0x54a524aa649cc3cd18830c4109),(1,p 0x54a524aa241cc3c91083084107),(1,p 0x54a524a9e39cc3491083084107),(1,p 0x2a529244f1ce60c5287),(3,p 0x14a503),(2,p 0x5294)] [])
theorem t1338_ok : checkTreeNode 11 72 5 [0,4,1,0,0,3,0,0,2,0] [] [] t1338 = true := by
  decide +kernel
def t1337 : CertTree := (.branch false t5104 [(1,t5105),(3,t5106),(4,t5107),(6,t5108),(7,t5109),(9,t5110)])
theorem t1337_ok : checkTreeNode 11 72 5 [4,0,1,0,0,3,0,0,2,0] [] [] t1337 = true := by
  dsimp only [t1337, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t5104_ok,t5105_ok,t5106_ok,t5107_ok,t5108_ok,t5109_ok,t5110_ok]
  decide +kernel
def t1336 : CertTree := (.dual 30 [(1,p 0xa94a49554a39889e31062cb),(2,p 0xa94a49554839879a2906249),(2,p 0x2a529254f1ce61a29081c7),(1,p 0x2a52921ce7162108145),(9,p 0x14a503)] [])
theorem t1336_ok : checkTreeNode 11 72 5 [0,0,1,0,0,3,0,0,2,0] [4] [] t1336 = true := by
  decide +kernel
def t244 : CertTree := (.branch false t1336 [(0,t1337),(1,t1338),(3,t1339),(4,t1340),(6,t1341),(7,t1342),(9,t1343)])
theorem t244_ok : checkTreeNode 11 72 4 [0,0,1,0,0,3,0,0,2,0] [] [] t244 = true := by
  dsimp only [t244, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t1336_ok,t1337_ok,t1338_ok,t1339_ok,t1340_ok,t1341_ok,t1342_ok,t1343_ok]
  decide +kernel
end Pure11L72
