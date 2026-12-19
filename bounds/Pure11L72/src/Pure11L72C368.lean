import Pure11L72C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000

namespace Pure11L72
open LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge
open LeapsInBounds.Golomb
def t225728 : CertTree := (.conflictDup 2 4 7 9)
theorem t225728_ok : checkTreeNode 11 72 15 [7,5,3,14,1,9,11,13,4,2] [] [] t225728 = true := by
  decide +kernel
def t225727 : CertTree := (.dual 30 [(1,p 0x78c41852082902),(2,p 0x68a41842082102),(2,p 0x2908),(1,p 0x2108)] [])
theorem t225727_ok : checkTreeNode 11 72 15 [7,5,3,0,1,9,11,13,4,2] [14] [] t225727 = true := by
  decide +kernel
def t220152 : CertTree := (.conflictDup 5 7 7 10)
theorem t220152_ok : checkTreeNode 11 72 14 [7,5,3,0,1,10,9,13,4,2] [] [] t220152 = true := by
  decide +kernel
def t220151 : CertTree := (.dual 30 [(1,p 0xa94838a418420a),(2,p 0x54a41c420c),(2,p 0x5210)] [])
theorem t220151_ok : checkTreeNode 11 72 14 [7,5,3,13,1,10,9,0,4,2] [] [] t220151 = true := by
  decide +kernel
def t220150 : CertTree := (.dual 30 [(1,p 0x15290714830841478c41852082902),(2,p 0xa94838841868a41842082102),(2,p 0xa4202908),(1,p 0x2108)] [])
theorem t220150_ok : checkTreeNode 11 72 14 [7,5,3,0,1,10,9,0,4,2] [13] [] t220150 = true := by
  decide +kernel
def t220149 : CertTree := (.branch false t225727 [(3,t225728)])
theorem t220149_ok : checkTreeNode 11 72 14 [7,5,3,0,1,9,11,13,4,2] [] [] t220149 = true := by
  dsimp only [t220149, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t225727_ok,t225728_ok]
  decide +kernel
def t220148 : CertTree := (.conflictDup 1 4 4 7)
theorem t220148_ok : checkTreeNode 11 72 14 [7,5,3,13,1,9,11,0,4,2] [] [] t220148 = true := by
  decide +kernel
def t220147 : CertTree := (.dual 30 [(1,p 0x15290714830841478c41852082902),(2,p 0xa94838841868a41842082102),(2,p 0xa4202908),(1,p 0x2108)] [])
theorem t220147_ok : checkTreeNode 11 72 14 [7,5,3,0,1,9,11,0,4,2] [13] [] t220147 = true := by
  decide +kernel
def t220146 : CertTree := (.conflictDup 5 7 7 10)
theorem t220146_ok : checkTreeNode 11 72 14 [5,7,3,0,1,8,11,13,4,2] [] [] t220146 = true := by
  decide +kernel
def t220145 : CertTree := (.dual 4 [(1,p 0x5210),(1,p 0x4210)] [])
theorem t220145_ok : checkTreeNode 11 72 14 [5,7,3,13,1,8,11,0,4,2] [] [] t220145 = true := by
  decide +kernel
def t220144 : CertTree := (.dual 4 [(1,p 0xa4202908),(1,p 0x84202908)] [])
theorem t220144_ok : checkTreeNode 11 72 14 [5,7,3,0,1,8,11,0,4,2] [13] [] t220144 = true := by
  decide +kernel
def t207330 : CertTree := (.branch false t220150 [(3,t220151),(7,t220152)])
theorem t207330_ok : checkTreeNode 11 72 13 [7,5,3,0,1,10,9,0,4,2] [] [] t207330 = true := by
  dsimp only [t207330, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t220150_ok,t220151_ok,t220152_ok]
  decide +kernel
def t207329 : CertTree := (.branch false t220147 [(3,t220148),(7,t220149)])
theorem t207329_ok : checkTreeNode 11 72 13 [7,5,3,0,1,9,11,0,4,2] [] [] t207329 = true := by
  dsimp only [t207329, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t220147_ok,t220148_ok,t220149_ok]
  decide +kernel
def t207328 : CertTree := (.branch false t220144 [(3,t220145),(7,t220146)])
theorem t207328_ok : checkTreeNode 11 72 13 [5,7,3,0,1,8,11,0,4,2] [] [] t207328 = true := by
  dsimp only [t207328, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t220144_ok,t220145_ok,t220146_ok]
  decide +kernel
def t182882 : CertTree := (.conflictDup 0 2 4 6)
theorem t182882_ok : checkTreeNode 11 72 12 [7,5,3,0,1,11,9,10,4,2] [] [] t182882 = true := by
  decide +kernel
def t182881 : CertTree := (.conflictDup 2 4 7 9)
theorem t182881_ok : checkTreeNode 11 72 12 [7,5,3,11,1,0,9,10,4,2] [] [] t182881 = true := by
  decide +kernel
def t182880 : CertTree := (.dual 30 [(1,p 0x54831478c41852082902),(2,p 0x44731468a41842082102),(2,p 0x3c63142908),(1,p 0x63182108)] [])
theorem t182880_ok : checkTreeNode 11 72 12 [7,5,3,0,1,0,9,10,4,2] [11] [] t182880 = true := by
  decide +kernel
def t182879 : CertTree := (.advance 0 2 t207330)
theorem t182879_ok : checkTreeNode 11 72 12 [7,5,3,0,1,10,9,0,4,2] [] [] t182879 = true := by
  dsimp only [t182879, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t207330_ok]
  decide +kernel
def t182878 : CertTree := (.conflictDup 0 3 7 9)
theorem t182878_ok : checkTreeNode 11 72 12 [7,5,3,0,1,9,0,11,4,2] [] [] t182878 = true := by
  decide +kernel
def t182877 : CertTree := (.advance 0 2 t207329)
theorem t182877_ok : checkTreeNode 11 72 12 [7,5,3,0,1,9,11,0,4,2] [] [] t182877 = true := by
  dsimp only [t182877, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t207329_ok]
  decide +kernel
def t182876 : CertTree := (.conflictDup 0 2 3 5)
theorem t182876_ok : checkTreeNode 11 72 12 [7,5,3,11,1,9,0,0,4,2] [] [] t182876 = true := by
  decide +kernel
def t182875 : CertTree := (.dual 30 [(1,p 0x2aa94730839478c41852082902),(2,p 0x2aa90730739468a41842082102),(2,p 0x153c73982908),(1,p 0x739c2108)] [])
theorem t182875_ok : checkTreeNode 11 72 12 [7,5,3,0,1,9,0,0,4,2] [11] [] t182875 = true := by
  decide +kernel
def t182874 : CertTree := (.conflictDup 2 5 7 10)
theorem t182874_ok : checkTreeNode 11 72 12 [5,0,3,11,1,7,10,9,4,2] [] [] t182874 = true := by
  decide +kernel
def t182873 : CertTree := (.conflictDup 0 3 6 8)
theorem t182873_ok : checkTreeNode 11 72 12 [5,11,3,0,1,7,10,9,4,2] [] [] t182873 = true := by
  decide +kernel
def t182872 : CertTree := (.dual 30 [(1,p 0xf1883162882),(2,p 0xd1483122082),(2,p 0x14840e1882),(1,p 0x10840a1082)] [])
theorem t182872_ok : checkTreeNode 11 72 12 [5,0,3,0,1,7,10,9,4,2] [11] [] t182872 = true := by
  decide +kernel
def t182871 : CertTree := (.conflictDup 4 7 7 10)
theorem t182871_ok : checkTreeNode 11 72 12 [5,10,3,0,1,7,9,11,4,2] [] [] t182871 = true := by
  decide +kernel
def t182870 : CertTree := (.conflictDup 0 2 2 5)
theorem t182870_ok : checkTreeNode 11 72 12 [5,10,3,11,1,7,9,0,4,2] [] [] t182870 = true := by
  decide +kernel
def t182869 : CertTree := (.dual 30 [(1,p 0x15290714830841478c41852082902),(2,p 0xa94838841868a41842082102),(2,p 0xa4202908),(1,p 0x2108)] [])
theorem t182869_ok : checkTreeNode 11 72 12 [5,10,3,0,1,7,9,0,4,2] [11] [] t182869 = true := by
  decide +kernel
def t182868 : CertTree := (.conflictDup 0 3 7 9)
theorem t182868_ok : checkTreeNode 11 72 12 [5,7,3,0,1,8,0,11,4,2] [] [] t182868 = true := by
  decide +kernel
def t182867 : CertTree := (.advance 0 2 t207328)
theorem t182867_ok : checkTreeNode 11 72 12 [5,7,3,0,1,8,11,0,4,2] [] [] t182867 = true := by
  dsimp only [t182867, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t207328_ok]
  decide +kernel
def t182866 : CertTree := (.conflictDup 0 2 3 5)
theorem t182866_ok : checkTreeNode 11 72 12 [5,7,3,11,1,8,0,0,4,2] [] [] t182866 = true := by
  decide +kernel
def t182865 : CertTree := (.dual 30 [(1,p 0x2aa94730839478c41852082902),(2,p 0x2aa90730739468a41842082102),(2,p 0x153c73982908),(1,p 0x739c2108)] [])
theorem t182865_ok : checkTreeNode 11 72 12 [5,7,3,0,1,8,0,0,4,2] [11] [] t182865 = true := by
  decide +kernel
def t149930 : CertTree := (.branch false t182880 [(3,t182881),(5,t182882)])
theorem t149930_ok : checkTreeNode 11 72 11 [7,5,3,0,1,0,9,10,4,2] [] [] t149930 = true := by
  dsimp only [t149930, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t182880_ok,t182881_ok,t182882_ok]
  decide +kernel
def t149929 : CertTree := (.advance 4 6 t182879)
theorem t149929_ok : checkTreeNode 11 72 11 [7,5,3,0,1,10,9,0,4,2] [] [] t149929 = true := by
  dsimp only [t149929, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t182879_ok]
  decide +kernel
def t149928 : CertTree := (.dual 30 [(1,p 0x54a41ca9062873103186),(2,p 0x2a520e4473143188),(2,p 0x29081e318a),(1,p 0x318c)] [])
theorem t149928_ok : checkTreeNode 11 72 11 [7,5,3,10,1,0,9,0,4,2] [] [] t149928 = true := by
  decide +kernel
def t149927 : CertTree := (.dual 30 [(1,p 0x2a520e54831478c41852082902),(2,p 0x2a520e44731468a41842082102),(2,p 0x52103c63142908),(1,p 0x63182108)] [])
theorem t149927_ok : checkTreeNode 11 72 11 [7,5,3,0,1,0,9,0,4,2] [10] [] t149927 = true := by
  decide +kernel
def t149926 : CertTree := (.branch false t182875 [(3,t182876),(6,t182877),(7,t182878)])
theorem t149926_ok : checkTreeNode 11 72 11 [7,5,3,0,1,9,0,0,4,2] [] [] t149926 = true := by
  dsimp only [t149926, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t182875_ok,t182876_ok,t182877_ok,t182878_ok]
  decide +kernel
def t149925 : CertTree := (.dual 6 [(1,p 0xd18830e1882)] [])
theorem t149925_ok : checkTreeNode 11 72 11 [5,0,3,0,1,8,10,7,4,2] [] [] t149925 = true := by
  decide +kernel
def t149924 : CertTree := (.conflictDup 2 4 7 10)
theorem t149924_ok : checkTreeNode 11 72 11 [5,0,3,10,1,8,0,7,4,2] [] [] t149924 = true := by
  decide +kernel
def t149923 : CertTree := (.conflictDup 1 3 7 10)
theorem t149923_ok : checkTreeNode 11 72 11 [5,10,3,0,1,8,0,7,4,2] [] [] t149923 = true := by
  decide +kernel
def t149922 : CertTree := (.dual 30 [(1,p 0x1528e610728f1883162882),(2,p 0x1520e60e728d1483122082),(2,p 0x1e39cc14840e1882),(1,p 0x39ce10840a1082)] [])
theorem t149922_ok : checkTreeNode 11 72 11 [5,0,3,0,1,8,0,7,4,2] [10] [] t149922 = true := by
  decide +kernel
def t149921 : CertTree := (.conflictDup 4 7 7 10)
theorem t149921_ok : checkTreeNode 11 72 11 [5,0,3,0,1,8,7,10,4,2] [] [] t149921 = true := by
  decide +kernel
def t149920 : CertTree := (.dual 30 [(1,p 0x54a41c520c2105162882),(2,p 0x2a520e2106122082),(2,p 0x29080e1882),(1,p 0xa1082)] [])
theorem t149920_ok : checkTreeNode 11 72 11 [5,0,3,10,1,8,7,0,4,2] [] [] t149920 = true := by
  decide +kernel
def t149919 : CertTree := (.conflictDup 0 2 5 7)
theorem t149919_ok : checkTreeNode 11 72 11 [5,10,3,0,1,8,7,0,4,2] [] [] t149919 = true := by
  decide +kernel
def t149918 : CertTree := (.dual 30 [(1,p 0x2a520e290610828f1883162882),(2,p 0x15290710830d1483122082),(2,p 0x521014840e1882),(1,p 0x10840a1082)] [])
theorem t149918_ok : checkTreeNode 11 72 11 [5,0,3,0,1,8,7,0,4,2] [10] [] t149918 = true := by
  decide +kernel
def t149917 : CertTree := (.branch false t182872 [(1,t182873),(3,t182874)])
theorem t149917_ok : checkTreeNode 11 72 11 [5,0,3,0,1,7,10,9,4,2] [] [] t149917 = true := by
  dsimp only [t149917, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t182872_ok,t182873_ok,t182874_ok]
  decide +kernel
def t149916 : CertTree := (.conflictDup 2 4 7 9)
theorem t149916_ok : checkTreeNode 11 72 11 [5,0,3,10,1,7,0,9,4,2] [] [] t149916 = true := by
  decide +kernel
def t149915 : CertTree := (.conflictDup 0 2 7 10)
theorem t149915_ok : checkTreeNode 11 72 11 [5,10,3,0,1,7,0,9,4,2] [] [] t149915 = true := by
  decide +kernel
def t149914 : CertTree := (.dual 30 [(1,p 0x1528e610728f1883162882),(2,p 0x1520e60e728d1483122082),(2,p 0x1e39cc14840e1882),(1,p 0x39ce10840a1082)] [])
theorem t149914_ok : checkTreeNode 11 72 11 [5,0,3,0,1,7,0,9,4,2] [10] [] t149914 = true := by
  decide +kernel
def t149913 : CertTree := (.conflictDup 5 7 7 10)
theorem t149913_ok : checkTreeNode 11 72 11 [5,0,3,0,1,7,9,10,4,2] [] [] t149913 = true := by
  decide +kernel
def t149912 : CertTree := (.dual 30 [(1,p 0x54a41c520c2105162882),(2,p 0x2a520e2106122082),(2,p 0x29080e1882),(1,p 0xa1082)] [])
theorem t149912_ok : checkTreeNode 11 72 11 [5,0,3,10,1,7,9,0,4,2] [] [] t149912 = true := by
  decide +kernel
def t149911 : CertTree := (.branch false t182869 [(3,t182870),(7,t182871)])
theorem t149911_ok : checkTreeNode 11 72 11 [5,10,3,0,1,7,9,0,4,2] [] [] t149911 = true := by
  dsimp only [t149911, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t182869_ok,t182870_ok,t182871_ok]
  decide +kernel
def t149910 : CertTree := (.dual 30 [(1,p 0x2a520e290610828f1883162882),(2,p 0x15290710830d1483122082),(2,p 0x521014840e1882),(1,p 0x10840a1082)] [])
theorem t149910_ok : checkTreeNode 11 72 11 [5,0,3,0,1,7,9,0,4,2] [10] [] t149910 = true := by
  decide +kernel
def t149909 : CertTree := (.conflictDup 0 2 7 9)
theorem t149909_ok : checkTreeNode 11 72 11 [5,9,3,0,1,7,0,10,4,2] [] [] t149909 = true := by
  decide +kernel
def t149908 : CertTree := (.conflictDup 0 3 5 7)
theorem t149908_ok : checkTreeNode 11 72 11 [5,9,3,0,1,7,10,0,4,2] [] [] t149908 = true := by
  decide +kernel
def t149907 : CertTree := (.conflictDup 0 2 2 5)
theorem t149907_ok : checkTreeNode 11 72 11 [5,9,3,10,1,7,0,0,4,2] [] [] t149907 = true := by
  decide +kernel
def t149906 : CertTree := (.dual 30 [(1,p 0x2aa94730839478c41852082902),(2,p 0x2aa90730739468a41842082102),(2,p 0x153c73982908),(1,p 0x739c2108)] [])
theorem t149906_ok : checkTreeNode 11 72 11 [5,9,3,0,1,7,0,0,4,2] [10] [] t149906 = true := by
  decide +kernel
def t149905 : CertTree := (.branch false t182865 [(3,t182866),(6,t182867),(7,t182868)])
theorem t149905_ok : checkTreeNode 11 72 11 [5,7,3,0,1,8,0,0,4,2] [] [] t149905 = true := by
  dsimp only [t149905, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t182865_ok,t182866_ok,t182867_ok,t182868_ok]
  decide +kernel
def t110704 : CertTree := (.conflictDup 0 2 7 10)
theorem t110704_ok : checkTreeNode 11 72 10 [7,8,3,0,1,0,5,9,4,2] [] [] t110704 = true := by
  decide +kernel
def t110703 : CertTree := (.conflictDup 0 2 4 7)
theorem t110703_ok : checkTreeNode 11 72 10 [7,8,3,0,1,9,5,0,4,2] [] [] t110703 = true := by
  decide +kernel
def t110702 : CertTree := (.dual 30 [(1,p 0x54a41ca9062873103186),(2,p 0x2a520e4473143188),(2,p 0x29081e318a),(1,p 0x318c)] [])
theorem t110702_ok : checkTreeNode 11 72 10 [7,8,3,9,1,0,5,0,4,2] [] [] t110702 = true := by
  decide +kernel
def t110701 : CertTree := (.dual 30 [(1,p 0x2a520e54831478c41852082902),(2,p 0x2a520e44731468a41842082102),(2,p 0x52103c63142908),(1,p 0x63182108)] [])
theorem t110701_ok : checkTreeNode 11 72 10 [7,8,3,0,1,0,5,0,4,2] [9] [] t110701 = true := by
  decide +kernel
def t110700 : CertTree := (.conflictDup 0 3 7 10)
theorem t110700_ok : checkTreeNode 11 72 10 [7,5,3,0,1,0,0,9,4,2] [] [] t110700 = true := by
  decide +kernel
def t110699 : CertTree := (.branch false t149927 [(3,t149928),(5,t149929),(7,t149930)])
theorem t110699_ok : checkTreeNode 11 72 10 [7,5,3,0,1,0,9,0,4,2] [] [] t110699 = true := by
  dsimp only [t110699, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t149927_ok,t149928_ok,t149929_ok,t149930_ok]
  decide +kernel
def t110698 : CertTree := (.advance 4 6 t149926)
theorem t110698_ok : checkTreeNode 11 72 10 [7,5,3,0,1,9,0,0,4,2] [] [] t110698 = true := by
  dsimp only [t110698, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t149926_ok]
  decide +kernel
def t110697 : CertTree := (.conflictDup 0 2 2 4)
theorem t110697_ok : checkTreeNode 11 72 10 [7,5,3,9,1,0,0,0,4,2] [] [] t110697 = true := by
  decide +kernel
def t110696 : CertTree := (.dual 30 [(1,p 0x55554831478c41852082902),(2,p 0x55544731468a41842082102),(2,p 0x54f3c63142908),(1,p 0x3c63182108)] [])
theorem t110696_ok : checkTreeNode 11 72 10 [7,5,3,0,1,0,0,0,4,2] [9] [] t110696 = true := by
  decide +kernel
def t110695 : CertTree := (.branch false t149922 [(1,t149923),(3,t149924),(6,t149925)])
theorem t110695_ok : checkTreeNode 11 72 10 [5,0,3,0,1,8,0,7,4,2] [] [] t110695 = true := by
  dsimp only [t110695, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t149922_ok,t149923_ok,t149924_ok,t149925_ok]
  decide +kernel
def t110694 : CertTree := (.branch false t149918 [(1,t149919),(3,t149920),(7,t149921)])
theorem t110694_ok : checkTreeNode 11 72 10 [5,0,3,0,1,8,7,0,4,2] [] [] t110694 = true := by
  dsimp only [t110694, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t149918_ok,t149919_ok,t149920_ok,t149921_ok]
  decide +kernel
def t110693 : CertTree := (.conflictDup 0 2 7 9)
theorem t110693_ok : checkTreeNode 11 72 10 [5,8,3,0,1,0,7,9,4,2] [] [] t110693 = true := by
  decide +kernel
def t110692 : CertTree := (.conflictDup 0 3 5 7)
theorem t110692_ok : checkTreeNode 11 72 10 [5,8,3,0,1,9,7,0,4,2] [] [] t110692 = true := by
  decide +kernel
def t110691 : CertTree := (.conflictDup 0 2 2 5)
theorem t110691_ok : checkTreeNode 11 72 10 [5,8,3,9,1,0,7,0,4,2] [] [] t110691 = true := by
  decide +kernel
def t110690 : CertTree := (.dual 30 [(1,p 0x2a520e54831478c41852082902),(2,p 0x2a520e44731468a41842082102),(2,p 0x52103c63142908),(1,p 0x63182108)] [])
theorem t110690_ok : checkTreeNode 11 72 10 [5,8,3,0,1,0,7,0,4,2] [9] [] t110690 = true := by
  decide +kernel
def t110689 : CertTree := (.branch false t149914 [(1,t149915),(3,t149916),(6,t149917)])
theorem t110689_ok : checkTreeNode 11 72 10 [5,0,3,0,1,7,0,9,4,2] [] [] t110689 = true := by
  dsimp only [t110689, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t149914_ok,t149915_ok,t149916_ok,t149917_ok]
  decide +kernel
def t110688 : CertTree := (.branch false t149910 [(1,t149911),(3,t149912),(7,t149913)])
theorem t110688_ok : checkTreeNode 11 72 10 [5,0,3,0,1,7,9,0,4,2] [] [] t110688 = true := by
  dsimp only [t110688, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t149910_ok,t149911_ok,t149912_ok,t149913_ok]
  decide +kernel
def t110687 : CertTree := (.dual 3 [(1,p 0xa9e39cc1ce50e1082)] [])
theorem t110687_ok : checkTreeNode 11 72 10 [5,0,3,9,1,7,0,0,4,2] [] [] t110687 = true := by
  decide +kernel
def t110686 : CertTree := (.branch false t149906 [(3,t149907),(6,t149908),(7,t149909)])
theorem t110686_ok : checkTreeNode 11 72 10 [5,9,3,0,1,7,0,0,4,2] [] [] t110686 = true := by
  dsimp only [t110686, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t149906_ok,t149907_ok,t149908_ok,t149909_ok]
  decide +kernel
def t110685 : CertTree := (.dual 30 [(1,p 0x55528e610728f1883162882),(2,p 0x55520e60e728d1483122082),(2,p 0xa9e39cc14840e1882),(1,p 0x39ce10840a1082)] [])
theorem t110685_ok : checkTreeNode 11 72 10 [5,0,3,0,1,7,0,0,4,2] [9] [] t110685 = true := by
  decide +kernel
def t110684 : CertTree := (.conflictDup 0 3 7 10)
theorem t110684_ok : checkTreeNode 11 72 10 [5,7,3,0,1,0,8,9,4,2] [] [] t110684 = true := by
  decide +kernel
def t110683 : CertTree := (.conflictDup 1 3 4 6)
theorem t110683_ok : checkTreeNode 11 72 10 [5,7,3,0,1,9,8,0,4,2] [] [] t110683 = true := by
  decide +kernel
def t110682 : CertTree := (.conflictDup 1 3 3 5)
theorem t110682_ok : checkTreeNode 11 72 10 [5,7,3,9,1,0,8,0,4,2] [] [] t110682 = true := by
  decide +kernel
def t110681 : CertTree := (.dual 30 [(1,p 0x2a520e54831478c41852082902),(2,p 0x2a520e44731468a41842082102),(2,p 0x52103c63142908),(1,p 0x63182108)] [])
theorem t110681_ok : checkTreeNode 11 72 10 [5,7,3,0,1,0,8,0,4,2] [9] [] t110681 = true := by
  decide +kernel
def t110680 : CertTree := (.advance 1 3 t149905)
theorem t110680_ok : checkTreeNode 11 72 10 [5,7,3,0,1,8,0,0,4,2] [] [] t110680 = true := by
  dsimp only [t110680, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t149905_ok]
  decide +kernel
def t70993 : CertTree := (.dual 4 [(1,p 0x78e628b14830e1882)] [])
theorem t70993_ok : checkTreeNode 11 72 9 [7,0,3,0,1,0,8,5,4,2] [] [] t70993 = true := by
  decide +kernel
def t70992 : CertTree := (.conflictDup 4 6 7 9)
theorem t70992_ok : checkTreeNode 11 72 9 [7,0,3,0,1,8,0,5,4,2] [] [] t70992 = true := by
  decide +kernel
def t70991 : CertTree := (.conflictDup 2 4 7 10)
theorem t70991_ok : checkTreeNode 11 72 9 [7,0,3,8,1,0,0,5,4,2] [] [] t70991 = true := by
  decide +kernel
def t70990 : CertTree := (.conflictDup 1 3 7 10)
theorem t70990_ok : checkTreeNode 11 72 9 [7,8,3,0,1,0,0,5,4,2] [] [] t70990 = true := by
  decide +kernel
def t70989 : CertTree := (.dual 30 [(1,p 0x2aa90628f1883162882),(2,p 0x2a88e628d1483122082),(2,p 0x79e318a14840e1882),(1,p 0x1e318c10840a1082)] [])
theorem t70989_ok : checkTreeNode 11 72 9 [7,0,3,0,1,0,0,5,4,2] [8] [] t70989 = true := by
  decide +kernel
def t70988 : CertTree := (.dual 4 [(1,p 0x78e628b14830e1882)] [])
theorem t70988_ok : checkTreeNode 11 72 9 [7,0,3,0,1,0,5,8,4,2] [] [] t70988 = true := by
  decide +kernel
def t70987 : CertTree := (.dual 9998 [(833,p 0x2a520e290614828f1c83162882),(3334,p 0x1084)] [])
theorem t70987_ok : checkTreeNode 11 72 9 [7,0,3,0,1,8,5,0,4,2] [] [] t70987 = true := by
  decide +kernel
def t70986 : CertTree := (.dual 6 [(1,p 0x2a520e3c7314318818c3161882)] [])
theorem t70986_ok : checkTreeNode 11 72 9 [7,0,3,8,1,0,5,0,4,2] [] [] t70986 = true := by
  decide +kernel
def t70985 : CertTree := (.branch false t110701 [(3,t110702),(5,t110703),(7,t110704)])
theorem t70985_ok : checkTreeNode 11 72 9 [7,8,3,0,1,0,5,0,4,2] [] [] t70985 = true := by
  dsimp only [t70985, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t110701_ok,t110702_ok,t110703_ok,t110704_ok]
  decide +kernel
def t70984 : CertTree := (.dual 30 [(1,p 0x54a41ca90628f1883162882),(2,p 0x54a41c88e628d1483122082),(2,p 0x29081e318a14840e1882),(1,p 0x318c10840a1082)] [])
theorem t70984_ok : checkTreeNode 11 72 9 [7,0,3,0,1,0,5,0,4,2] [8] [] t70984 = true := by
  decide +kernel
def t70983 : CertTree := (.branch false t110696 [(3,t110697),(5,t110698),(6,t110699),(7,t110700)])
theorem t70983_ok : checkTreeNode 11 72 9 [7,5,3,0,1,0,0,0,4,2] [] [] t70983 = true := by
  dsimp only [t70983, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t110696_ok,t110697_ok,t110698_ok,t110699_ok,t110700_ok]
  decide +kernel
def t70982 : CertTree := (.dual 4 [(1,p 0x78e628b14830e1882)] [])
theorem t70982_ok : checkTreeNode 11 72 9 [5,0,3,0,1,0,8,7,4,2] [] [] t70982 = true := by
  decide +kernel
def t70981 : CertTree := (.advance 4 6 t110695)
theorem t70981_ok : checkTreeNode 11 72 9 [5,0,3,0,1,8,0,7,4,2] [] [] t70981 = true := by
  dsimp only [t70981, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t110695_ok]
  decide +kernel
def t70980 : CertTree := (.conflictDup 2 4 7 9)
theorem t70980_ok : checkTreeNode 11 72 9 [5,0,3,8,1,0,0,7,4,2] [] [] t70980 = true := by
  decide +kernel
def t70979 : CertTree := (.conflictDup 0 2 7 10)
theorem t70979_ok : checkTreeNode 11 72 9 [5,8,3,0,1,0,0,7,4,2] [] [] t70979 = true := by
  decide +kernel
def t70978 : CertTree := (.dual 30 [(1,p 0x2aa90628f1883162882),(2,p 0x2a88e628d1483122082),(2,p 0x79e318a14840e1882),(1,p 0x1e318c10840a1082)] [])
theorem t70978_ok : checkTreeNode 11 72 9 [5,0,3,0,1,0,0,7,4,2] [8] [] t70978 = true := by
  decide +kernel
def t70977 : CertTree := (.dual 4 [(1,p 0x78e628b14830e1882)] [])
theorem t70977_ok : checkTreeNode 11 72 9 [5,0,3,0,1,0,7,8,4,2] [] [] t70977 = true := by
  decide +kernel
def t70976 : CertTree := (.advance 4 6 t110694)
theorem t70976_ok : checkTreeNode 11 72 9 [5,0,3,0,1,8,7,0,4,2] [] [] t70976 = true := by
  dsimp only [t70976, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t110694_ok]
  decide +kernel
def t70975 : CertTree := (.dual 6 [(1,p 0x2a520e3c7314318818c3161882)] [])
theorem t70975_ok : checkTreeNode 11 72 9 [5,0,3,8,1,0,7,0,4,2] [] [] t70975 = true := by
  decide +kernel
def t70974 : CertTree := (.branch false t110690 [(3,t110691),(5,t110692),(7,t110693)])
theorem t70974_ok : checkTreeNode 11 72 9 [5,8,3,0,1,0,7,0,4,2] [] [] t70974 = true := by
  dsimp only [t70974, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t110690_ok,t110691_ok,t110692_ok,t110693_ok]
  decide +kernel
def t70973 : CertTree := (.dual 30 [(1,p 0x54a41ca90628f1883162882),(2,p 0x54a41c88e628d1483122082),(2,p 0x29081e318a14840e1882),(1,p 0x318c10840a1082)] [])
theorem t70973_ok : checkTreeNode 11 72 9 [5,0,3,0,1,0,7,0,4,2] [8] [] t70973 = true := by
  decide +kernel
def t70972 : CertTree := (.branch false t110685 [(1,t110686),(3,t110687),(6,t110688),(7,t110689)])
theorem t70972_ok : checkTreeNode 11 72 9 [5,0,3,0,1,7,0,0,4,2] [] [] t70972 = true := by
  dsimp only [t70972, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t110685_ok,t110686_ok,t110687_ok,t110688_ok,t110689_ok]
  decide +kernel
def t70971 : CertTree := (.conflictDup 0 2 7 9)
theorem t70971_ok : checkTreeNode 11 72 9 [5,7,3,0,1,0,0,8,4,2] [] [] t70971 = true := by
  decide +kernel
def t70970 : CertTree := (.branch false t110681 [(3,t110682),(5,t110683),(7,t110684)])
theorem t70970_ok : checkTreeNode 11 72 9 [5,7,3,0,1,0,8,0,4,2] [] [] t70970 = true := by
  dsimp only [t70970, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t110681_ok,t110682_ok,t110683_ok,t110684_ok]
  decide +kernel
def t70969 : CertTree := (.advance 4 6 t110680)
theorem t70969_ok : checkTreeNode 11 72 9 [5,7,3,0,1,8,0,0,4,2] [] [] t70969 = true := by
  dsimp only [t70969, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t110680_ok]
  decide +kernel
def t70968 : CertTree := (.conflictDup 0 2 2 5)
theorem t70968_ok : checkTreeNode 11 72 9 [5,7,3,8,1,0,0,0,4,2] [] [] t70968 = true := by
  decide +kernel
def t70967 : CertTree := (.dual 30 [(1,p 0x55554831478c41852082902),(2,p 0x55544731468a41842082102),(2,p 0x54f3c63142908),(1,p 0x3c63182108)] [])
theorem t70967_ok : checkTreeNode 11 72 9 [5,7,3,0,1,0,0,0,4,2] [8] [] t70967 = true := by
  decide +kernel
def t39037 : CertTree := (.dual 4 [(1,p 0xf1cc51629061c7)] [])
theorem t39037_ok : checkTreeNode 11 72 8 [0,0,3,0,1,0,7,5,4,2] [] [] t39037 = true := by
  decide +kernel
def t39036 : CertTree := (.dual 10000 [(714,p 0x2a51cc28e51e390634d),(715,p 0x1c7),(3571,p 0x3)] [])
theorem t39036_ok : checkTreeNode 11 72 8 [0,0,3,0,1,7,0,5,4,2] [] [] t39036 = true := by
  decide +kernel
def t39035 : CertTree := (.conflictDup 2 5 7 10)
theorem t39035_ok : checkTreeNode 11 72 8 [0,0,3,7,1,0,0,5,4,2] [] [] t39035 = true := by
  decide +kernel
def t39034 : CertTree := (.dual 10 [(1,p 0x153c731458a4187),(1,p 0x1134631458a4187),(1,p 0x3cd18c50a4205),(1,p 0x1e68c6285)] [])
theorem t39034_ok : checkTreeNode 11 72 8 [0,7,3,0,1,0,0,5,4,2] [] [] t39034 = true := by
  decide +kernel
def t39033 : CertTree := (.branch false t70989 [(1,t70990),(3,t70991),(5,t70992),(6,t70993)])
theorem t39033_ok : checkTreeNode 11 72 8 [7,0,3,0,1,0,0,5,4,2] [] [] t39033 = true := by
  dsimp only [t39033, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t70989_ok,t70990_ok,t70991_ok,t70992_ok,t70993_ok]
  decide +kernel
def t39032 : CertTree := (.dual 30 [(1,p 0x55520c51e31062cb),(2,p 0x5511cc51a2906249),(2,p 0xf3c631429081c7),(1,p 0x3c63182108145),(9,p 0x3)] [])
theorem t39032_ok : checkTreeNode 11 72 8 [0,0,3,0,1,0,0,5,4,2] [7] [] t39032 = true := by
  decide +kernel
def t39031 : CertTree := (.dual 4 [(1,p 0xf1cc51629061c7)] [])
theorem t39031_ok : checkTreeNode 11 72 8 [0,0,3,0,1,0,5,7,4,2] [] [] t39031 = true := by
  decide +kernel
def t39030 : CertTree := (.dual 10000 [(714,p 0x54a41c520c29051e390634d),(715,p 0x4a101c7),(3571,p 0x3)] [])
theorem t39030_ok : checkTreeNode 11 72 8 [0,0,3,0,1,7,5,0,4,2] [] [] t39030 = true := by
  decide +kernel
def t39029 : CertTree := (.dual 9999 [(667,p 0x2a520e4c731439882c9),(666,p 0x2a520e4473143988249),(1334,p 0x143),(3333,p 0x3)] [])
theorem t39029_ok : checkTreeNode 11 72 8 [0,0,3,7,1,0,5,0,4,2] [] [] t39029 = true := by
  decide +kernel
def t39028 : CertTree := (.dual 10003 [(417,p 0x54a41ca94628f1c830c410b),(416,p 0x54a41c78e628d14830a4107),(417,p 0x2a520e3c731458a4187),(5417,p 0x3)] [])
theorem t39028_ok : checkTreeNode 11 72 8 [0,7,3,0,1,0,5,0,4,2] [] [] t39028 = true := by
  decide +kernel
def t39027 : CertTree := (.branch false t70984 [(1,t70985),(3,t70986),(5,t70987),(7,t70988)])
theorem t39027_ok : checkTreeNode 11 72 8 [7,0,3,0,1,0,5,0,4,2] [] [] t39027 = true := by
  dsimp only [t39027, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t70984_ok,t70985_ok,t70986_ok,t70987_ok,t70988_ok]
  decide +kernel
def t39026 : CertTree := (.dual 30 [(1,p 0xa94839520c51e31062cb),(2,p 0xa9483911cc51a2906249),(2,p 0x52103c631429081c7),(1,p 0x63182108145),(9,p 0x3)] [])
theorem t39026_ok : checkTreeNode 11 72 8 [0,0,3,0,1,0,5,0,4,2] [7] [] t39026 = true := by
  decide +kernel
def t39025 : CertTree := (.dual 10 [(1,p 0x153c731458a4187),(1,p 0x1134631458a4187),(1,p 0x3cd18c50a4205),(1,p 0x1e68c6285)] [])
theorem t39025_ok : checkTreeNode 11 72 8 [0,5,3,0,1,0,0,7,4,2] [] [] t39025 = true := by
  decide +kernel
def t39024 : CertTree := (.dual 9999 [(476,p 0x54a41ca94628f1c830c410b),(476,p 0x54a41c78e628b14830a4107),(238,p 0x2a520e3c731458a4187),(5477,p 0x3)] [])
theorem t39024_ok : checkTreeNode 11 72 8 [0,5,3,0,1,0,7,0,4,2] [] [] t39024 = true := by
  decide +kernel
def t39023 : CertTree := (.conflictDup 1 3 4 6)
theorem t39023_ok : checkTreeNode 11 72 8 [0,5,3,0,1,7,0,0,4,2] [] [] t39023 = true := by
  decide +kernel
def t39022 : CertTree := (.conflictDup 1 3 3 5)
theorem t39022_ok : checkTreeNode 11 72 8 [0,5,3,7,1,0,0,0,4,2] [] [] t39022 = true := by
  decide +kernel
def t39021 : CertTree := (.advance 1 3 t70983)
theorem t39021_ok : checkTreeNode 11 72 8 [7,5,3,0,1,0,0,0,4,2] [] [] t39021 = true := by
  dsimp only [t39021, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t70983_ok]
  decide +kernel
def t39020 : CertTree := (.dual 30 [(1,p 0xaaaa90628f18830a410b),(2,p 0xaaa88e628d1483084109),(2,p 0x153cf18c50a4207),(1,p 0xf18c6084205),(9,p 0x3)] [])
theorem t39020_ok : checkTreeNode 11 72 8 [0,5,3,0,1,0,0,0,4,2] [7] [] t39020 = true := by
  decide +kernel
def t39019 : CertTree := (.branch false t70978 [(1,t70979),(3,t70980),(5,t70981),(6,t70982)])
theorem t39019_ok : checkTreeNode 11 72 8 [5,0,3,0,1,0,0,7,4,2] [] [] t39019 = true := by
  dsimp only [t39019, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t70978_ok,t70979_ok,t70980_ok,t70981_ok,t70982_ok]
  decide +kernel
def t39018 : CertTree := (.branch false t70973 [(1,t70974),(3,t70975),(5,t70976),(7,t70977)])
theorem t39018_ok : checkTreeNode 11 72 8 [5,0,3,0,1,0,7,0,4,2] [] [] t39018 = true := by
  dsimp only [t39018, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t70973_ok,t70974_ok,t70975_ok,t70976_ok,t70977_ok]
  decide +kernel
def t39017 : CertTree := (.advance 4 6 t70972)
theorem t39017_ok : checkTreeNode 11 72 8 [5,0,3,0,1,7,0,0,4,2] [] [] t39017 = true := by
  dsimp only [t39017, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t70972_ok]
  decide +kernel
def t39016 : CertTree := (.dual 9999 [(1176,p 0x5553c7314398818c3162882),(589,p 0xa9e68c62863101084),(1176,p 0x2239ce)] [])
theorem t39016_ok : checkTreeNode 11 72 8 [5,0,3,7,1,0,0,0,4,2] [] [] t39016 = true := by
  decide +kernel
def t39015 : CertTree := (.branch false t70967 [(3,t70968),(5,t70969),(6,t70970),(7,t70971)])
theorem t39015_ok : checkTreeNode 11 72 8 [5,7,3,0,1,0,0,0,4,2] [] [] t39015 = true := by
  dsimp only [t39015, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t70967_ok,t70968_ok,t70969_ok,t70970_ok,t70971_ok]
  decide +kernel
def t39014 : CertTree := (.dual 30 [(1,p 0xaaaa90628f1883162882),(2,p 0xaaa88e628d1483122082),(2,p 0x2a79e318a14840e1882),(1,p 0x1e318c10840a1082)] [])
theorem t39014_ok : checkTreeNode 11 72 8 [5,0,3,0,1,0,0,0,4,2] [7] [] t39014 = true := by
  decide +kernel
def t18804 : CertTree := (.branch false t39032 [(0,t39033),(1,t39034),(3,t39035),(5,t39036),(6,t39037)])
theorem t18804_ok : checkTreeNode 11 72 7 [0,0,3,0,1,0,0,5,4,2] [] [] t18804 = true := by
  dsimp only [t18804, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t39032_ok,t39033_ok,t39034_ok,t39035_ok,t39036_ok,t39037_ok]
  decide +kernel
def t18803 : CertTree := (.branch false t39026 [(0,t39027),(1,t39028),(3,t39029),(5,t39030),(7,t39031)])
theorem t18803_ok : checkTreeNode 11 72 7 [0,0,3,0,1,0,5,0,4,2] [] [] t18803 = true := by
  dsimp only [t18803, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t39026_ok,t39027_ok,t39028_ok,t39029_ok,t39030_ok,t39031_ok]
  decide +kernel
def t18802 : CertTree := (.branch false t39020 [(0,t39021),(3,t39022),(5,t39023),(6,t39024),(7,t39025)])
theorem t18802_ok : checkTreeNode 11 72 7 [0,5,3,0,1,0,0,0,4,2] [] [] t18802 = true := by
  dsimp only [t18802, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t39020_ok,t39021_ok,t39022_ok,t39023_ok,t39024_ok,t39025_ok]
  decide +kernel
def t18801 : CertTree := (.branch false t39014 [(1,t39015),(3,t39016),(5,t39017),(6,t39018),(7,t39019)])
theorem t18801_ok : checkTreeNode 11 72 7 [5,0,3,0,1,0,0,0,4,2] [] [] t18801 = true := by
  dsimp only [t18801, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t39014_ok,t39015_ok,t39016_ok,t39017_ok,t39018_ok,t39019_ok]
  decide +kernel
def t6849 : CertTree := (.advance 8 10 t18804)
theorem t6849_ok : checkTreeNode 11 72 6 [0,0,3,0,1,0,0,5,4,2] [] [] t6849 = true := by
  dsimp only [t6849, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t18804_ok]
  decide +kernel
def t6848 : CertTree := (.advance 8 10 t18803)
theorem t6848_ok : checkTreeNode 11 72 6 [0,0,3,0,1,0,5,0,4,2] [] [] t6848 = true := by
  dsimp only [t6848, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t18803_ok]
  decide +kernel
def t6847 : CertTree := (.conflictDup 4 6 8 10)
theorem t6847_ok : checkTreeNode 11 72 6 [0,0,3,0,1,5,0,0,4,2] [] [] t6847 = true := by
  decide +kernel
def t6846 : CertTree := (.conflictDup 3 5 8 10)
theorem t6846_ok : checkTreeNode 11 72 6 [0,0,3,5,1,0,0,0,4,2] [] [] t6846 = true := by
  decide +kernel
def t6845 : CertTree := (.advance 8 10 t18802)
theorem t6845_ok : checkTreeNode 11 72 6 [0,5,3,0,1,0,0,0,4,2] [] [] t6845 = true := by
  dsimp only [t6845, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t18802_ok]
  decide +kernel
def t6844 : CertTree := (.advance 8 10 t18801)
theorem t6844_ok : checkTreeNode 11 72 6 [5,0,3,0,1,0,0,0,4,2] [] [] t6844 = true := by
  dsimp only [t6844, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t18801_ok]
  decide +kernel
def t6843 : CertTree := (.dual 30 [(1,p 0x1555520c51e31062cb),(2,p 0x155511cc51a2906249),(2,p 0x54f3c631429081c7),(1,p 0x3c63182108145),(9,p 0x3)] [])
theorem t6843_ok : checkTreeNode 11 72 6 [0,0,3,0,1,0,0,0,4,2] [5] [] t6843 = true := by
  decide +kernel
def t1951 : CertTree := (.dual 30 [(1,p 0x55529072a418a3cd2cb),(2,p 0x555290722398a34b249),(2,p 0x1529081e318a2c71c7),(1,p 0x1494863182108145),(9,p 0x3)] [])
theorem t1951_ok : checkTreeNode 11 72 5 [0,0,0,0,1,0,3,0,0,2] [4] [] t1951 = true := by
  decide +kernel
def t1948 : CertTree := (.branch false t6843 [(0,t6844),(1,t6845),(3,t6846),(5,t6847),(6,t6848),(7,t6849)])
theorem t1948_ok : checkTreeNode 11 72 5 [0,0,3,0,1,0,0,0,4,2] [] [] t1948 = true := by
  dsimp only [t1948, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t6843_ok,t6844_ok,t6845_ok,t6846_ok,t6847_ok,t6848_ok,t6849_ok]
  decide +kernel
end Pure11L72
