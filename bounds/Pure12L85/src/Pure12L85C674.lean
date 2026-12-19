import Pure12L85C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000

namespace Pure12L85
open LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge
open LeapsInBounds.Golomb
def t209990 : CertTree := (.conflictDup 3 6 6 9)
theorem t209990_ok : checkTreeNode 12 85 16 [4,1,0,8,10,6,7,15,2,9,3] [] [] t209990 = true := by
  decide +kernel
def t209989 : CertTree := (.conflictDup 2 4 4 7)
theorem t209989_ok : checkTreeNode 12 85 16 [4,1,15,8,10,6,7,0,2,9,3] [] [] t209989 = true := by
  decide +kernel
def t209988 : CertTree := (.dual 48 [(2,p 0xb968389418420a34518828c2),(1,p 0x5c941c420c2c418820c2),(2,p 0x5c841c420c24418820c2),(3,p 0x22420e1c318818c2),(1,p 0x4210)] [])
theorem t209988_ok : checkTreeNode 12 85 16 [4,1,0,8,10,6,7,0,2,9,3] [15] [] t209988 = true := by
  decide +kernel
def t209987 : CertTree := (.conflictDup 3 6 6 8)
theorem t209987_ok : checkTreeNode 12 85 16 [4,1,0,7,6,10,8,15,2,9,3] [] [] t209987 = true := by
  decide +kernel
def t209986 : CertTree := (.conflictDup 1 3 4 6)
theorem t209986_ok : checkTreeNode 12 85 16 [4,1,15,7,6,10,8,0,2,9,3] [] [] t209986 = true := by
  decide +kernel
def t209985 : CertTree := (.dual 48 [(2,p 0xb968389418420a34518828c2),(1,p 0x5c941c420c2c418820c2),(2,p 0x5c841c420c24418820c2),(3,p 0x22420e1c318818c2),(1,p 0x4210)] [])
theorem t209985_ok : checkTreeNode 12 85 16 [4,1,0,7,6,10,8,0,2,9,3] [15] [] t209985 = true := by
  decide +kernel
def t207178 : CertTree := (.branch false t209988 [(2,t209989),(7,t209990)])
theorem t207178_ok : checkTreeNode 12 85 15 [4,1,0,8,10,6,7,0,2,9,3] [] [] t207178 = true := by
  dsimp only [t207178, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t209988_ok,t209989_ok,t209990_ok]
  decide +kernel
def t207177 : CertTree := (.conflictDup 4 7 7 11)
theorem t207177_ok : checkTreeNode 12 85 15 [4,1,0,7,12,6,9,14,2,8,3] [] [] t207177 = true := by
  decide +kernel
def t207176 : CertTree := (.conflictDup 1 3 5 7)
theorem t207176_ok : checkTreeNode 12 85 15 [4,1,14,7,12,6,9,0,2,8,3] [] [] t207176 = true := by
  decide +kernel
def t207175 : CertTree := (.dual 48 [(2,p 0xb968389418420a34518828c2),(1,p 0x5c941c420c2c418820c2),(2,p 0x5c841c420c24418820c2),(3,p 0x22420e1c318818c2),(1,p 0x4210)] [])
theorem t207175_ok : checkTreeNode 12 85 15 [4,1,0,7,12,6,9,0,2,8,3] [14] [] t207175 = true := by
  decide +kernel
def t207174 : CertTree := (.conflictDup 3 6 7 11)
theorem t207174_ok : checkTreeNode 12 85 15 [4,1,0,9,6,12,7,14,2,8,3] [] [] t207174 = true := by
  decide +kernel
def t207173 : CertTree := (.conflictDup 0 3 5 7)
theorem t207173_ok : checkTreeNode 12 85 15 [4,1,14,9,6,12,7,0,2,8,3] [] [] t207173 = true := by
  decide +kernel
def t207172 : CertTree := (.dual 48 [(2,p 0xb968389418420a34518828c2),(1,p 0x5c941c420c2c418820c2),(2,p 0x5c841c420c24418820c2),(3,p 0x22420e1c318818c2),(1,p 0x4210)] [])
theorem t207172_ok : checkTreeNode 12 85 15 [4,1,0,9,6,12,7,0,2,8,3] [14] [] t207172 = true := by
  decide +kernel
def t207171 : CertTree := (.branch false t209985 [(2,t209986),(7,t209987)])
theorem t207171_ok : checkTreeNode 12 85 15 [4,1,0,7,6,10,8,0,2,9,3] [] [] t207171 = true := by
  dsimp only [t207171, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t209985_ok,t209986_ok,t209987_ok]
  decide +kernel
def t199190 : CertTree := (.advance 8 11 t207178)
theorem t199190_ok : checkTreeNode 12 85 14 [4,1,0,8,10,6,7,0,2,9,3] [] [] t199190 = true := by
  dsimp only [t199190, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t207178_ok]
  decide +kernel
def t199189 : CertTree := (.branch false t207175 [(2,t207176),(7,t207177)])
theorem t199189_ok : checkTreeNode 12 85 14 [4,1,0,7,12,6,9,0,2,8,3] [] [] t199189 = true := by
  dsimp only [t199189, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t207175_ok,t207176_ok,t207177_ok]
  decide +kernel
def t199188 : CertTree := (.branch false t207172 [(2,t207173),(7,t207174)])
theorem t199188_ok : checkTreeNode 12 85 14 [4,1,0,9,6,12,7,0,2,8,3] [] [] t199188 = true := by
  dsimp only [t199188, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t207172_ok,t207173_ok,t207174_ok]
  decide +kernel
def t199187 : CertTree := (.advance 8 11 t207171)
theorem t199187_ok : checkTreeNode 12 85 14 [4,1,0,7,6,10,8,0,2,9,3] [] [] t199187 = true := by
  dsimp only [t199187, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t207171_ok]
  decide +kernel
def t181265 : CertTree := (.advance 5 7 t199190)
theorem t181265_ok : checkTreeNode 12 85 13 [4,1,0,8,10,6,7,0,2,9,3] [] [] t181265 = true := by
  dsimp only [t181265, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t199190_ok]
  decide +kernel
def t181264 : CertTree := (.dual 48 [(2,p 0x22394834518828c2),(1,p 0x1e31482c418820c2),(2,p 0x1e314824418820c2),(3,p 0x1a29481c318818c2),(1,p 0x294a)] [])
theorem t181264_ok : checkTreeNode 12 85 13 [4,1,0,7,0,6,9,12,2,8,3] [] [] t181264 = true := by
  decide +kernel
def t181263 : CertTree := (.advance 8 11 t199189)
theorem t181263_ok : checkTreeNode 12 85 13 [4,1,0,7,12,6,9,0,2,8,3] [] [] t181263 = true := by
  dsimp only [t181263, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t199189_ok]
  decide +kernel
def t181262 : CertTree := (.conflictDup 1 3 8 11)
theorem t181262_ok : checkTreeNode 12 85 13 [4,1,12,7,0,6,9,0,2,8,3] [] [] t181262 = true := by
  decide +kernel
def t181261 : CertTree := (.dual 48 [(2,p 0x2e5a0e250622394834518828c2),(1,p 0x2e4a0e21061e31482c418820c2),(2,p 0x2e420e21061e314824418820c2),(3,p 0x1121071a29481c318818c2),(1,p 0x8420294a)] [])
theorem t181261_ok : checkTreeNode 12 85 13 [4,1,0,7,0,6,9,0,2,8,3] [12] [] t181261 = true := by
  decide +kernel
def t181260 : CertTree := (.dual 48 [(2,p 0x4c8314398834518828c2),(1,p 0x44731431882c418820c2),(2,p 0x447314318824418820c2),(3,p 0x1e318a1c318818c2),(1,p 0x318c)] [])
theorem t181260_ok : checkTreeNode 12 85 13 [4,1,0,9,6,0,7,12,2,8,3] [] [] t181260 = true := by
  decide +kernel
def t181259 : CertTree := (.advance 8 11 t199188)
theorem t181259_ok : checkTreeNode 12 85 13 [4,1,0,9,6,12,7,0,2,8,3] [] [] t181259 = true := by
  dsimp only [t181259, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t199188_ok]
  decide +kernel
def t181258 : CertTree := (.conflictDup 1 3 8 11)
theorem t181258_ok : checkTreeNode 12 85 13 [4,1,12,9,6,0,7,0,2,8,3] [] [] t181258 = true := by
  decide +kernel
def t181257 : CertTree := (.dual 48 [(2,p 0x2e5a0e4c8314398834518828c2),(1,p 0x2e4a0e44731431882c418820c2),(2,p 0x2e420e447314318824418820c2),(3,p 0x1121071e318a1c318818c2),(1,p 0x8420318c)] [])
theorem t181257_ok : checkTreeNode 12 85 13 [4,1,0,9,6,0,7,0,2,8,3] [12] [] t181257 = true := by
  decide +kernel
def t181256 : CertTree := (.advance 3 5 t199187)
theorem t181256_ok : checkTreeNode 12 85 13 [4,1,0,7,6,10,8,0,2,9,3] [] [] t181256 = true := by
  dsimp only [t181256, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t199187_ok]
  decide +kernel
def t150328 : CertTree := (.advance 9 11 t181265)
theorem t150328_ok : checkTreeNode 12 85 12 [4,1,0,8,10,6,7,0,2,9,3] [] [] t150328 = true := by
  dsimp only [t150328, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t181265_ok]
  decide +kernel
def t150327 : CertTree := (.branch false t181261 [(2,t181262),(4,t181263),(7,t181264)])
theorem t150327_ok : checkTreeNode 12 85 12 [4,1,0,7,0,6,9,0,2,8,3] [] [] t150327 = true := by
  dsimp only [t150327, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t181261_ok,t181262_ok,t181263_ok,t181264_ok]
  decide +kernel
def t150326 : CertTree := (.branch false t181257 [(2,t181258),(5,t181259),(7,t181260)])
theorem t150326_ok : checkTreeNode 12 85 12 [4,1,0,9,6,0,7,0,2,8,3] [] [] t150326 = true := by
  dsimp only [t150326, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t181257_ok,t181258_ok,t181259_ok,t181260_ok]
  decide +kernel
def t150325 : CertTree := (.advance 9 11 t181256)
theorem t150325_ok : checkTreeNode 12 85 12 [4,1,0,7,6,10,8,0,2,9,3] [] [] t150325 = true := by
  dsimp only [t150325, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t181256_ok]
  decide +kernel
def t110898 : CertTree := (.conflictDup 5 7 9 11)
theorem t110898_ok : checkTreeNode 12 85 11 [4,1,0,9,8,6,7,0,2,10,3] [] [] t110898 = true := by
  decide +kernel
def t110897 : CertTree := (.conflictDup 3 5 6 8)
theorem t110897_ok : checkTreeNode 12 85 11 [4,1,0,9,8,6,7,10,2,0,3] [] [] t110897 = true := by
  decide +kernel
def t110896 : CertTree := (.dual 48 [(2,p 0x5cb524b968389418420a),(1,p 0x2e5a925c941c420c),(2,p 0x2e5a925c841c420c),(3,p 0x172d4922420e),(1,p 0xb5284210)] [])
theorem t110896_ok : checkTreeNode 12 85 11 [4,1,10,9,8,6,7,0,2,0,3] [] [] t110896 = true := by
  decide +kernel
def t110895 : CertTree := (.dual 48 [(2,p 0x5cb524b968389418420a34518828c2),(1,p 0x2e5a925c941c420c2c418820c2),(2,p 0x2e5a925c841c420c24418820c2),(3,p 0x172d4922420e1c318818c2),(1,p 0xb5284210)] [])
theorem t110895_ok : checkTreeNode 12 85 11 [4,1,0,9,8,6,7,0,2,0,3] [10] [] t110895 = true := by
  decide +kernel
def t110894 : CertTree := (.conflictDup 7 9 9 11)
theorem t110894_ok : checkTreeNode 12 85 11 [4,1,0,8,0,6,7,10,2,9,3] [] [] t110894 = true := by
  decide +kernel
def t110893 : CertTree := (.advance 8 10 t150328)
theorem t110893_ok : checkTreeNode 12 85 11 [4,1,0,8,10,6,7,0,2,9,3] [] [] t110893 = true := by
  dsimp only [t110893, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t150328_ok]
  decide +kernel
def t110892 : CertTree := (.conflictDup 1 3 8 10)
theorem t110892_ok : checkTreeNode 12 85 11 [4,1,10,8,0,6,7,0,2,9,3] [] [] t110892 = true := by
  decide +kernel
def t110891 : CertTree := (.dual 48 [(2,p 0x2e5a0e250622394834518828c2),(1,p 0x2e4a0e21061e31482c418820c2),(2,p 0x2e420e21061e314824418820c2),(3,p 0x1121071a29481c318818c2),(1,p 0x8420294a)] [])
theorem t110891_ok : checkTreeNode 12 85 11 [4,1,0,8,0,6,7,0,2,9,3] [10] [] t110891 = true := by
  decide +kernel
def t110890 : CertTree := (.conflictDup 5 7 9 11)
theorem t110890_ok : checkTreeNode 12 85 11 [4,1,0,8,9,6,7,0,2,10,3] [] [] t110890 = true := by
  decide +kernel
def t110889 : CertTree := (.conflictDup 3 5 6 8)
theorem t110889_ok : checkTreeNode 12 85 11 [4,1,0,8,9,6,7,10,2,0,3] [] [] t110889 = true := by
  decide +kernel
def t110888 : CertTree := (.conflictDup 0 3 4 6)
theorem t110888_ok : checkTreeNode 12 85 11 [4,1,10,8,9,6,7,0,2,0,3] [] [] t110888 = true := by
  decide +kernel
def t110887 : CertTree := (.dual 48 [(2,p 0x5cb524b968389418420a34518828c2),(1,p 0x2e5a925c941c420c2c418820c2),(2,p 0x2e5a925c841c420c24418820c2),(3,p 0x172d4922420e1c318818c2),(1,p 0xb5284210)] [])
theorem t110887_ok : checkTreeNode 12 85 11 [4,1,0,8,9,6,7,0,2,0,3] [10] [] t110887 = true := by
  decide +kernel
def t110886 : CertTree := (.advance 9 11 t150327)
theorem t110886_ok : checkTreeNode 12 85 11 [4,1,0,7,0,6,9,0,2,8,3] [] [] t110886 = true := by
  dsimp only [t110886, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t150327_ok]
  decide +kernel
def t110885 : CertTree := (.conflictDup 4 6 8 11)
theorem t110885_ok : checkTreeNode 12 85 11 [4,1,0,7,9,6,8,0,2,10,3] [] [] t110885 = true := by
  decide +kernel
def t110884 : CertTree := (.dual 48 [(2,p 0xb96a48b5205a8e34518828c2),(1,p 0x5cb5245a902c418820c2),(2,p 0x5cb5245a9024418820c2),(3,p 0x2e5a921c318818c2),(1,p 0x5a94)] [])
theorem t110884_ok : checkTreeNode 12 85 11 [4,1,0,7,9,6,8,10,2,0,3] [] [] t110884 = true := by
  decide +kernel
def t110883 : CertTree := (.conflictDup 0 3 4 6)
theorem t110883_ok : checkTreeNode 12 85 11 [4,1,10,7,9,6,8,0,2,0,3] [] [] t110883 = true := by
  decide +kernel
def t110882 : CertTree := (.dual 48 [(2,p 0x5cb524b968389418420a34518828c2),(1,p 0x2e5a925c941c420c2c418820c2),(2,p 0x2e5a925c841c420c24418820c2),(3,p 0x172d4922420e1c318818c2),(1,p 0xb5284210)] [])
theorem t110882_ok : checkTreeNode 12 85 11 [4,1,0,7,9,6,8,0,2,0,3] [10] [] t110882 = true := by
  decide +kernel
def t110881 : CertTree := (.advance 9 11 t150326)
theorem t110881_ok : checkTreeNode 12 85 11 [4,1,0,9,6,0,7,0,2,8,3] [] [] t110881 = true := by
  dsimp only [t110881, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t150326_ok]
  decide +kernel
def t110880 : CertTree := (.conflictDup 4 6 8 11)
theorem t110880_ok : checkTreeNode 12 85 11 [4,1,0,8,6,9,7,0,2,10,3] [] [] t110880 = true := by
  decide +kernel
def t110879 : CertTree := (.dual 48 [(2,p 0xb96a48b5205a8e34518828c2),(1,p 0x5cb5245a902c418820c2),(2,p 0x5cb5245a9024418820c2),(3,p 0x2e5a921c318818c2),(1,p 0x5a94)] [])
theorem t110879_ok : checkTreeNode 12 85 11 [4,1,0,8,6,9,7,10,2,0,3] [] [] t110879 = true := by
  decide +kernel
def t110878 : CertTree := (.conflictDup 0 3 4 6)
theorem t110878_ok : checkTreeNode 12 85 11 [4,1,10,8,6,9,7,0,2,0,3] [] [] t110878 = true := by
  decide +kernel
def t110877 : CertTree := (.dual 48 [(2,p 0x5cb524b968389418420a34518828c2),(1,p 0x2e5a925c941c420c2c418820c2),(2,p 0x2e5a925c841c420c24418820c2),(3,p 0x172d4922420e1c318818c2),(1,p 0xb5284210)] [])
theorem t110877_ok : checkTreeNode 12 85 11 [4,1,0,8,6,9,7,0,2,0,3] [10] [] t110877 = true := by
  decide +kernel
def t110876 : CertTree := (.conflictDup 7 9 9 11)
theorem t110876_ok : checkTreeNode 12 85 11 [4,1,0,7,6,0,8,10,2,9,3] [] [] t110876 = true := by
  decide +kernel
def t110875 : CertTree := (.advance 8 10 t150325)
theorem t110875_ok : checkTreeNode 12 85 11 [4,1,0,7,6,10,8,0,2,9,3] [] [] t110875 = true := by
  dsimp only [t110875, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t150325_ok]
  decide +kernel
def t110874 : CertTree := (.conflictDup 1 3 8 10)
theorem t110874_ok : checkTreeNode 12 85 11 [4,1,10,7,6,0,8,0,2,9,3] [] [] t110874 = true := by
  decide +kernel
def t110873 : CertTree := (.dual 48 [(2,p 0x2e5a0e4c8314398834518828c2),(1,p 0x2e4a0e44731431882c418820c2),(2,p 0x2e420e447314318824418820c2),(3,p 0x1121071e318a1c318818c2),(1,p 0x8420318c)] [])
theorem t110873_ok : checkTreeNode 12 85 11 [4,1,0,7,6,0,8,0,2,9,3] [10] [] t110873 = true := by
  decide +kernel
def t72868 : CertTree := (.conflictDup 4 6 8 11)
theorem t72868_ok : checkTreeNode 12 85 10 [4,1,0,0,8,6,7,0,2,9,3] [] [] t72868 = true := by
  decide +kernel
def t72867 : CertTree := (.dual 48 [(2,p 0x2e5a922d4816a38f34518828c2),(1,p 0x172d4916a40d2c418820c2),(2,p 0x172d4916a40d24418820c2),(3,p 0xb96a48b1c318818c2),(1,p 0xb5282108)] [])
theorem t72867_ok : checkTreeNode 12 85 10 [4,1,0,0,8,6,7,9,2,0,3] [] [] t72867 = true := by
  decide +kernel
def t72866 : CertTree := (.branch false t110895 [(2,t110896),(7,t110897),(9,t110898)])
theorem t72866_ok : checkTreeNode 12 85 10 [4,1,0,9,8,6,7,0,2,0,3] [] [] t72866 = true := by
  dsimp only [t72866, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t110895_ok,t110896_ok,t110897_ok,t110898_ok]
  decide +kernel
def t72865 : CertTree := (.conflictDup 0 3 4 6)
theorem t72865_ok : checkTreeNode 12 85 10 [4,1,9,0,8,6,7,0,2,0,3] [] [] t72865 = true := by
  decide +kernel
def t72864 : CertTree := (.dual 48 [(2,p 0x172d492e5a0e250610828f34518828c2),(1,p 0xb96a497250710830d2c418820c2),(2,p 0xb96a497210710830d24418820c2),(3,p 0x5cb524890838b1c318818c2),(1,p 0x16a5084202108)] [])
theorem t72864_ok : checkTreeNode 12 85 10 [4,1,0,0,8,6,7,0,2,0,3] [9] [] t72864 = true := by
  decide +kernel
def t72863 : CertTree := (.branch false t110891 [(2,t110892),(4,t110893),(7,t110894)])
theorem t72863_ok : checkTreeNode 12 85 10 [4,1,0,8,0,6,7,0,2,9,3] [] [] t72863 = true := by
  dsimp only [t72863, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t110891_ok,t110892_ok,t110893_ok,t110894_ok]
  decide +kernel
def t72862 : CertTree := (.dual 48 [(2,p 0x5cb5245a902d4722394834518828c2),(1,p 0x2e5a922d481e31482c418820c2),(2,p 0x2e5a922d481e314824418820c2),(3,p 0x172d491a29481c318818c2),(1,p 0xb528294a)] [])
theorem t72862_ok : checkTreeNode 12 85 10 [4,1,0,8,0,6,7,9,2,0,3] [] [] t72862 = true := by
  decide +kernel
def t72861 : CertTree := (.branch false t110887 [(2,t110888),(7,t110889),(9,t110890)])
theorem t72861_ok : checkTreeNode 12 85 10 [4,1,0,8,9,6,7,0,2,0,3] [] [] t72861 = true := by
  dsimp only [t72861, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t110887_ok,t110888_ok,t110889_ok,t110890_ok]
  decide +kernel
def t72860 : CertTree := (.dual 9998 [(333,p 0x2e5a925c941c4a0c3c72903146),(667,p 0x172d49264a0e21061a3148),(667,p 0xb96a49321071a3148),(666,p 0xb96a49321071a2948)] [])
theorem t72860_ok : checkTreeNode 12 85 10 [4,1,9,8,0,6,7,0,2,0,3] [] [] t72860 = true := by
  decide +kernel
def t72859 : CertTree := (.dual 48 [(2,p 0x172d492e5a0e250622394834518828c2),(1,p 0x172d492e4a0e21061e31482c418820c2),(2,p 0x172d492e420e21061e314824418820c2),(3,p 0xb96a49121071a29481c318818c2),(1,p 0x16a508420294a)] [])
theorem t72859_ok : checkTreeNode 12 85 10 [4,1,0,8,0,6,7,0,2,0,3] [9] [] t72859 = true := by
  decide +kernel
def t72858 : CertTree := (.conflictDup 7 9 9 11)
theorem t72858_ok : checkTreeNode 12 85 10 [4,1,0,7,0,6,0,9,2,8,3] [] [] t72858 = true := by
  decide +kernel
def t72857 : CertTree := (.advance 8 10 t110886)
theorem t72857_ok : checkTreeNode 12 85 10 [4,1,0,7,0,6,9,0,2,8,3] [] [] t72857 = true := by
  dsimp only [t72857, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t110886_ok]
  decide +kernel
def t72856 : CertTree := (.dual 2 [(1,p 0x4cf1ce60e18c4)] [])
theorem t72856_ok : checkTreeNode 12 85 10 [4,1,0,7,9,6,0,0,2,8,3] [] [] t72856 = true := by
  decide +kernel
def t72855 : CertTree := (.conflictDup 1 3 8 10)
theorem t72855_ok : checkTreeNode 12 85 10 [4,1,9,7,0,6,0,0,2,8,3] [] [] t72855 = true := by
  decide +kernel
def t72854 : CertTree := (.dual 48 [(2,p 0x5d724e622394834518828c2),(1,p 0x5d320e61e31482c418820c2),(2,p 0x5d120e61e314824418820c2),(3,p 0x4511ce61a29481c318818c2),(1,p 0x44739c294a)] [])
theorem t72854_ok : checkTreeNode 12 85 10 [4,1,0,7,0,6,0,0,2,8,3] [9] [] t72854 = true := by
  decide +kernel
def t72853 : CertTree := (.conflictDup 5 7 8 11)
theorem t72853_ok : checkTreeNode 12 85 10 [4,1,0,7,0,6,8,0,2,9,3] [] [] t72853 = true := by
  decide +kernel
def t72852 : CertTree := (.dual 48 [(2,p 0x5cb5245a902d4722394834518828c2),(1,p 0x2e5a922d481e31482c418820c2),(2,p 0x2e5a922d481e314824418820c2),(3,p 0x172d491a29481c318818c2),(1,p 0xb528294a)] [])
theorem t72852_ok : checkTreeNode 12 85 10 [4,1,0,7,0,6,8,9,2,0,3] [] [] t72852 = true := by
  decide +kernel
def t72851 : CertTree := (.branch false t110882 [(2,t110883),(7,t110884),(9,t110885)])
theorem t72851_ok : checkTreeNode 12 85 10 [4,1,0,7,9,6,8,0,2,0,3] [] [] t72851 = true := by
  dsimp only [t72851, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t110882_ok,t110883_ok,t110884_ok,t110885_ok]
  decide +kernel
def t72850 : CertTree := (.conflictDup 0 3 5 7)
theorem t72850_ok : checkTreeNode 12 85 10 [4,1,9,7,0,6,8,0,2,0,3] [] [] t72850 = true := by
  decide +kernel
def t72849 : CertTree := (.dual 48 [(2,p 0x172d492e5a0e250622394834518828c2),(1,p 0x172d492e4a0e21061e31482c418820c2),(2,p 0x172d492e420e21061e314824418820c2),(3,p 0xb96a49121071a29481c318818c2),(1,p 0x16a508420294a)] [])
theorem t72849_ok : checkTreeNode 12 85 10 [4,1,0,7,0,6,8,0,2,0,3] [9] [] t72849 = true := by
  decide +kernel
def t72848 : CertTree := (.conflictDup 4 6 8 11)
theorem t72848_ok : checkTreeNode 12 85 10 [4,1,0,7,8,6,0,0,2,9,3] [] [] t72848 = true := by
  decide +kernel
def t72847 : CertTree := (.dual 6 [(1,p 0x5cb5245a904c839839ca24418820c2)] [])
theorem t72847_ok : checkTreeNode 12 85 10 [4,1,0,7,8,6,0,9,2,0,3] [] [] t72847 = true := by
  decide +kernel
def t72846 : CertTree := (.conflictDup 3 5 5 7)
theorem t72846_ok : checkTreeNode 12 85 10 [4,1,0,7,8,6,9,0,2,0,3] [] [] t72846 = true := by
  decide +kernel
def t72845 : CertTree := (.conflictDup 0 3 4 6)
theorem t72845_ok : checkTreeNode 12 85 10 [4,1,9,7,8,6,0,0,2,0,3] [] [] t72845 = true := by
  decide +kernel
def t72844 : CertTree := (.dual 48 [(2,p 0x172d492eb92730839439c834518828c2),(1,p 0xb96a4974c839839ca2c418820c2),(2,p 0xb96a49744839839ca24418820c2),(3,p 0x5cb5248a239cc1c318818c2),(1,p 0x2d4a2239ce)] [])
theorem t72844_ok : checkTreeNode 12 85 10 [4,1,0,7,8,6,0,0,2,0,3] [9] [] t72844 = true := by
  decide +kernel
def t72843 : CertTree := (.conflictDup 7 9 9 11)
theorem t72843_ok : checkTreeNode 12 85 10 [4,1,0,0,6,0,7,9,2,8,3] [] [] t72843 = true := by
  decide +kernel
def t72842 : CertTree := (.dual 10000 [(3333,p 0x12840b1c318818c2),(3334,p 0x84202108)] [])
theorem t72842_ok : checkTreeNode 12 85 10 [4,1,0,0,6,9,7,0,2,8,3] [] [] t72842 = true := by
  decide +kernel
def t72841 : CertTree := (.advance 8 10 t110881)
theorem t72841_ok : checkTreeNode 12 85 10 [4,1,0,9,6,0,7,0,2,8,3] [] [] t72841 = true := by
  dsimp only [t72841, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t110881_ok]
  decide +kernel
def t72840 : CertTree := (.conflictDup 1 3 8 10)
theorem t72840_ok : checkTreeNode 12 85 10 [4,1,9,0,6,0,7,0,2,8,3] [] [] t72840 = true := by
  decide +kernel
def t72839 : CertTree := (.dual 48 [(2,p 0x5cb41c990628f34518828c2),(1,p 0x5c941c88e628d2c418820c2),(2,p 0x5c841c88e628d24418820c2),(3,p 0x44841c78c628b1c318818c2),(1,p 0x1084063182108)] [])
theorem t72839_ok : checkTreeNode 12 85 10 [4,1,0,0,6,0,7,0,2,8,3] [9] [] t72839 = true := by
  decide +kernel
def t72838 : CertTree := (.conflictDup 4 6 8 11)
theorem t72838_ok : checkTreeNode 12 85 10 [4,1,0,0,6,8,7,0,2,9,3] [] [] t72838 = true := by
  decide +kernel
def t72837 : CertTree := (.dual 48 [(2,p 0x2e5a922d4816a38f34518828c2),(1,p 0x172d4916a40d2c418820c2),(2,p 0x172d4916a40d24418820c2),(3,p 0xb96a48b1c318818c2),(1,p 0xb5282108)] [])
theorem t72837_ok : checkTreeNode 12 85 10 [4,1,0,0,6,8,7,9,2,0,3] [] [] t72837 = true := by
  decide +kernel
def t72836 : CertTree := (.conflictDup 3 5 5 7)
theorem t72836_ok : checkTreeNode 12 85 10 [4,1,0,9,6,8,7,0,2,0,3] [] [] t72836 = true := by
  decide +kernel
def t72835 : CertTree := (.conflictDup 0 3 4 6)
theorem t72835_ok : checkTreeNode 12 85 10 [4,1,9,0,6,8,7,0,2,0,3] [] [] t72835 = true := by
  decide +kernel
def t72834 : CertTree := (.dual 48 [(2,p 0x172d492e5a0e250610828f34518828c2),(1,p 0xb96a497250710830d2c418820c2),(2,p 0xb96a497210710830d24418820c2),(3,p 0x5cb524890838b1c318818c2),(1,p 0x16a5084202108)] [])
theorem t72834_ok : checkTreeNode 12 85 10 [4,1,0,0,6,8,7,0,2,0,3] [9] [] t72834 = true := by
  decide +kernel
def t72833 : CertTree := (.conflictDup 3 5 8 11)
theorem t72833_ok : checkTreeNode 12 85 10 [4,1,0,8,6,0,7,0,2,9,3] [] [] t72833 = true := by
  decide +kernel
def t72832 : CertTree := (.dual 48 [(2,p 0xb96a48b5205a8e4c8314398834518828c2),(1,p 0x5cb5245a9044731431882c418820c2),(2,p 0x5cb5245a90447314318824418820c2),(3,p 0x172d491e318a1c318818c2),(1,p 0xb528318c)] [])
theorem t72832_ok : checkTreeNode 12 85 10 [4,1,0,8,6,0,7,9,2,0,3] [] [] t72832 = true := by
  decide +kernel
def t72831 : CertTree := (.branch false t110877 [(2,t110878),(7,t110879),(9,t110880)])
theorem t72831_ok : checkTreeNode 12 85 10 [4,1,0,8,6,9,7,0,2,0,3] [] [] t72831 = true := by
  dsimp only [t72831, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t110877_ok,t110878_ok,t110879_ok,t110880_ok]
  decide +kernel
def t72830 : CertTree := (.conflictDup 0 3 3 5)
theorem t72830_ok : checkTreeNode 12 85 10 [4,1,9,8,6,0,7,0,2,0,3] [] [] t72830 = true := by
  decide +kernel
def t72829 : CertTree := (.dual 48 [(2,p 0x172d492e5a0e4c8314398834518828c2),(1,p 0x172d492e4a0e44731431882c418820c2),(2,p 0x172d492e420e447314318824418820c2),(3,p 0xb96a49121071e318a1c318818c2),(1,p 0x16a508420318c)] [])
theorem t72829_ok : checkTreeNode 12 85 10 [4,1,0,8,6,0,7,0,2,0,3] [9] [] t72829 = true := by
  decide +kernel
def t72828 : CertTree := (.branch false t110873 [(2,t110874),(5,t110875),(7,t110876)])
theorem t72828_ok : checkTreeNode 12 85 10 [4,1,0,7,6,0,8,0,2,9,3] [] [] t72828 = true := by
  dsimp only [t72828, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t110873_ok,t110874_ok,t110875_ok,t110876_ok]
  decide +kernel
def t72827 : CertTree := (.dual 48 [(2,p 0xb96a48b5205a8e4c8314398834518828c2),(1,p 0x5cb5245a9044731431882c418820c2),(2,p 0x5cb5245a90447314318824418820c2),(3,p 0x172d491e318a1c318818c2),(1,p 0xb528318c)] [])
theorem t72827_ok : checkTreeNode 12 85 10 [4,1,0,7,6,0,8,9,2,0,3] [] [] t72827 = true := by
  decide +kernel
def t72826 : CertTree := (.dual 9 [(1,p 0x2e5a925ca41c4a0c2c518828c2)] [])
theorem t72826_ok : checkTreeNode 12 85 10 [4,1,0,7,6,9,8,0,2,0,3] [] [] t72826 = true := by
  decide +kernel
def t72825 : CertTree := (.dual 48 [(2,p 0x2e5a925cb41c99062873103186),(1,p 0x172d492e4a0e4473143188),(2,p 0x172d492e420e4473143188),(3,p 0xb96a49121071e318a),(1,p 0x16a508420318c)] [])
theorem t72825_ok : checkTreeNode 12 85 10 [4,1,9,7,6,0,8,0,2,0,3] [] [] t72825 = true := by
  decide +kernel
def t72824 : CertTree := (.dual 48 [(2,p 0x172d492e5a0e4c8314398834518828c2),(1,p 0x172d492e4a0e44731431882c418820c2),(2,p 0x172d492e420e447314318824418820c2),(3,p 0xb96a49121071e318a1c318818c2),(1,p 0x16a508420318c)] [])
theorem t72824_ok : checkTreeNode 12 85 10 [4,1,0,7,6,0,8,0,2,0,3] [9] [] t72824 = true := by
  decide +kernel
def t39408 : CertTree := (.conflictDup 5 7 8 11)
theorem t39408_ok : checkTreeNode 12 85 9 [4,1,0,0,0,6,7,0,2,8,3] [] [] t39408 = true := by
  decide +kernel
def t39407 : CertTree := (.dual 48 [(2,p 0xb96a48b5205a8e44f34518828c2),(1,p 0x5cb5245a903cd2c418820c2),(2,p 0x5cb5245a903cd24418820c2),(3,p 0x2e5a9234b1c318818c2),(1,p 0x2d4a162108)] [])
theorem t39407_ok : checkTreeNode 12 85 9 [4,1,0,0,0,6,7,8,2,0,3] [] [] t39407 = true := by
  decide +kernel
def t39406 : CertTree := (.branch false t72864 [(2,t72865),(3,t72866),(7,t72867),(9,t72868)])
theorem t39406_ok : checkTreeNode 12 85 9 [4,1,0,0,8,6,7,0,2,0,3] [] [] t39406 = true := by
  dsimp only [t39406, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t72864_ok,t72865_ok,t72866_ok,t72867_ok,t72868_ok]
  decide +kernel
def t39405 : CertTree := (.branch false t72859 [(2,t72860),(4,t72861),(7,t72862),(9,t72863)])
theorem t39405_ok : checkTreeNode 12 85 9 [4,1,0,8,0,6,7,0,2,0,3] [] [] t39405 = true := by
  dsimp only [t39405, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t72859_ok,t72860_ok,t72861_ok,t72862_ok,t72863_ok]
  decide +kernel
def t39404 : CertTree := (.conflictDup 0 3 5 7)
theorem t39404_ok : checkTreeNode 12 85 9 [4,1,8,0,0,6,7,0,2,0,3] [] [] t39404 = true := by
  decide +kernel
def t39403 : CertTree := (.dual 48 [(2,p 0x2e5a925cb41c4a0c44f34518828c2),(1,p 0x2e5a925c941c420c3cd2c418820c2),(2,p 0x2e5a925c841c420c3cd24418820c2),(3,p 0x172d4922420e34b1c318818c2),(1,p 0x5a942108162108)] [])
theorem t39403_ok : checkTreeNode 12 85 9 [4,1,0,0,0,6,7,0,2,0,3] [8] [] t39403 = true := by
  decide +kernel
def t39402 : CertTree := (.conflictDup 4 6 8 11)
theorem t39402_ok : checkTreeNode 12 85 9 [4,1,0,0,7,6,0,0,2,8,3] [] [] t39402 = true := by
  decide +kernel
def t39401 : CertTree := (.dual 6 [(1,p 0x172d4916a41320e60e728d24418820c2)] [])
theorem t39401_ok : checkTreeNode 12 85 9 [4,1,0,0,7,6,0,8,2,0,3] [] [] t39401 = true := by
  decide +kernel
def t39400 : CertTree := (.dual 10000 [(588,p 0x172d492e5a0e290612828f34618828c2),(588,p 0x172d4912840d1c318818c2),(589,p 0x172d4912840b1c318818c2)] [])
theorem t39400_ok : checkTreeNode 12 85 9 [4,1,0,0,7,6,8,0,2,0,3] [] [] t39400 = true := by
  decide +kernel
def t39399 : CertTree := (.dual 16 [(1,p 0x172d492eb92730939439c834618830c2),(2,p 0x2e5a924cf1ce60e18c4)] [])
theorem t39399_ok : checkTreeNode 12 85 9 [4,1,0,8,7,6,0,0,2,0,3] [] [] t39399 = true := by
  decide +kernel
def t39398 : CertTree := (.conflictDup 0 3 4 6)
theorem t39398_ok : checkTreeNode 12 85 9 [4,1,8,0,7,6,0,0,2,0,3] [] [] t39398 = true := by
  decide +kernel
def t39397 : CertTree := (.dual 48 [(2,p 0x2e5a925d724e610728f34518828c2),(1,p 0x2e5a925d320e60e728d2c418820c2),(2,p 0x2e5a925d120e60e728d24418820c2),(3,p 0x172d492288e730b1c318818c2),(1,p 0x5a9444739c2108)] [])
theorem t39397_ok : checkTreeNode 12 85 9 [4,1,0,0,7,6,0,0,2,0,3] [8] [] t39397 = true := by
  decide +kernel
def t39396 : CertTree := (.branch false t72854 [(2,t72855),(4,t72856),(6,t72857),(7,t72858)])
theorem t39396_ok : checkTreeNode 12 85 9 [4,1,0,7,0,6,0,0,2,8,3] [] [] t39396 = true := by
  dsimp only [t39396, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t72854_ok,t72855_ok,t72856_ok,t72857_ok,t72858_ok]
  decide +kernel
def t39395 : CertTree := (.dual 6 [(1,p 0x172d4916a41320e61e314824418820c2)] [])
theorem t39395_ok : checkTreeNode 12 85 9 [4,1,0,7,0,6,0,8,2,0,3] [] [] t39395 = true := by
  decide +kernel
def t39394 : CertTree := (.branch false t72849 [(2,t72850),(4,t72851),(7,t72852),(9,t72853)])
theorem t39394_ok : checkTreeNode 12 85 9 [4,1,0,7,0,6,8,0,2,0,3] [] [] t39394 = true := by
  dsimp only [t39394, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t72849_ok,t72850_ok,t72851_ok,t72852_ok,t72853_ok]
  decide +kernel
def t39393 : CertTree := (.branch false t72844 [(2,t72845),(6,t72846),(7,t72847),(9,t72848)])
theorem t39393_ok : checkTreeNode 12 85 9 [4,1,0,7,8,6,0,0,2,0,3] [] [] t39393 = true := by
  dsimp only [t39393, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t72844_ok,t72845_ok,t72846_ok,t72847_ok,t72848_ok]
  decide +kernel
def t39392 : CertTree := (.dual 48 [(2,p 0x172d492eb9273111ca40c51852882942),(1,p 0x5cb524ba641cc3c62902946),(2,p 0x2e5a925d120e61e3148),(3,p 0x2e5a924511ce61a2948),(1,p 0x5a9444739c294a)] [])
theorem t39392_ok : checkTreeNode 12 85 9 [4,1,8,7,0,6,0,0,2,0,3] [] [] t39392 = true := by
  decide +kernel
def t39391 : CertTree := (.dual 48 [(2,p 0x2e5a925d724e622394834518828c2),(1,p 0x2e5a925d320e61e31482c418820c2),(2,p 0x2e5a925d120e61e314824418820c2),(3,p 0x2e5a924511ce61a29481c318818c2),(1,p 0x5a9444739c294a)] [])
theorem t39391_ok : checkTreeNode 12 85 9 [4,1,0,7,0,6,0,0,2,0,3] [8] [] t39391 = true := by
  decide +kernel
def t39390 : CertTree := (.branch false t72839 [(2,t72840),(3,t72841),(5,t72842),(7,t72843)])
theorem t39390_ok : checkTreeNode 12 85 9 [4,1,0,0,6,0,7,0,2,8,3] [] [] t39390 = true := by
  dsimp only [t39390, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t72839_ok,t72840_ok,t72841_ok,t72842_ok,t72843_ok]
  decide +kernel
def t39389 : CertTree := (.dual 48 [(2,p 0x172d4916a40b51c990628f34518828c2),(1,p 0xb96a48b52088e628d2c418820c2),(2,p 0xb96a48b52088e628d24418820c2),(3,p 0x5cb52478c628b1c318818c2),(1,p 0x16a5063182108)] [])
theorem t39389_ok : checkTreeNode 12 85 9 [4,1,0,0,6,0,7,8,2,0,3] [] [] t39389 = true := by
  decide +kernel
def t39388 : CertTree := (.branch false t72834 [(2,t72835),(3,t72836),(7,t72837),(9,t72838)])
theorem t39388_ok : checkTreeNode 12 85 9 [4,1,0,0,6,8,7,0,2,0,3] [] [] t39388 = true := by
  dsimp only [t39388, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t72834_ok,t72835_ok,t72836_ok,t72837_ok,t72838_ok]
  decide +kernel
def t39387 : CertTree := (.branch false t72829 [(2,t72830),(5,t72831),(7,t72832),(9,t72833)])
theorem t39387_ok : checkTreeNode 12 85 9 [4,1,0,8,6,0,7,0,2,0,3] [] [] t39387 = true := by
  dsimp only [t39387, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t72829_ok,t72830_ok,t72831_ok,t72832_ok,t72833_ok]
  decide +kernel
def t39386 : CertTree := (.dual 4 [(1,p 0xb96a49325071e398a2c420c2104)] [])
theorem t39386_ok : checkTreeNode 12 85 9 [4,1,8,0,6,0,7,0,2,0,3] [] [] t39386 = true := by
  decide +kernel
def t39385 : CertTree := (.dual 48 [(2,p 0x2e5a925cb41c990628f34518828c2),(1,p 0x2e5a925c941c88e628d2c418820c2),(2,p 0x2e5a925c841c88e628d24418820c2),(3,p 0x2e5a9244841c78c628b1c318818c2),(1,p 0x2d4a1084063182108)] [])
theorem t39385_ok : checkTreeNode 12 85 9 [4,1,0,0,6,0,7,0,2,0,3] [8] [] t39385 = true := by
  decide +kernel
def t39384 : CertTree := (.conflictDup 3 5 8 11)
theorem t39384_ok : checkTreeNode 12 85 9 [4,1,0,7,6,0,0,0,2,8,3] [] [] t39384 = true := by
  decide +kernel
def t39383 : CertTree := (.dual 16 [(1,p 0x172d4916a4154c831439882c518828c2),(1,p 0x172d4916a41344731431882c418820c2),(1,p 0xa528318c)] [])
theorem t39383_ok : checkTreeNode 12 85 9 [4,1,0,7,6,0,0,8,2,0,3] [] [] t39383 = true := by
  decide +kernel
def t39382 : CertTree := (.branch false t72824 [(2,t72825),(5,t72826),(7,t72827),(9,t72828)])
theorem t39382_ok : checkTreeNode 12 85 9 [4,1,0,7,6,0,8,0,2,0,3] [] [] t39382 = true := by
  dsimp only [t39382, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t72824_ok,t72825_ok,t72826_ok,t72827_ok,t72828_ok]
  decide +kernel
def t39381 : CertTree := (.dual 9998 [(526,p 0x172d492eb92730939439c834618828c2),(263,p 0x172d492e98e730739439c82c518820c2),(1053,p 0x2e5a924cf1ce60e18c4)] [])
theorem t39381_ok : checkTreeNode 12 85 9 [4,1,0,7,6,8,0,0,2,0,3] [] [] t39381 = true := by
  decide +kernel
def t39380 : CertTree := (.conflictDup 0 3 3 5)
theorem t39380_ok : checkTreeNode 12 85 9 [4,1,8,7,6,0,0,0,2,0,3] [] [] t39380 = true := by
  decide +kernel
def t39379 : CertTree := (.dual 48 [(2,p 0x2e5a925d74c8314398834518828c2),(1,p 0x2e5a925d344731431882c418820c2),(2,p 0x2e5a925d1447314318824418820c2),(3,p 0x172d492289e318a1c318818c2),(1,p 0xb52889e318c)] [])
theorem t39379_ok : checkTreeNode 12 85 9 [4,1,0,7,6,0,0,0,2,0,3] [8] [] t39379 = true := by
  decide +kernel
def t19558 : CertTree := (.dual 5 [(1,p 0x99e39cc34b1c318818c2),(1,p 0x4cf1ce61648e18c4),(1,p 0x111ce7162108)] [])
theorem t19558_ok : checkTreeNode 12 85 8 [4,1,0,0,0,6,0,0,2,7,3] [] [] t19558 = true := by
  decide +kernel
def t19557 : CertTree := (.dual 10001 [(526,p 0x2e5a922d482649cc3cd2c418820c2),(527,p 0x2e5a922d482641cc3cd2c418820c2),(526,p 0x2e5a922d482641cc3cd24418818c2),(526,p 0xa528294a)] [])
theorem t19557_ok : checkTreeNode 12 85 8 [4,1,0,0,0,6,0,7,2,0,3] [] [] t19557 = true := by
  decide +kernel
def t19556 : CertTree := (.branch false t39403 [(2,t39404),(3,t39405),(4,t39406),(7,t39407),(9,t39408)])
theorem t19556_ok : checkTreeNode 12 85 8 [4,1,0,0,0,6,7,0,2,0,3] [] [] t19556 = true := by
  dsimp only [t19556, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t39403_ok,t39404_ok,t39405_ok,t39406_ok,t39407_ok,t39408_ok]
  decide +kernel
def t19555 : CertTree := (.branch false t39397 [(2,t39398),(3,t39399),(6,t39400),(7,t39401),(9,t39402)])
theorem t19555_ok : checkTreeNode 12 85 8 [4,1,0,0,7,6,0,0,2,0,3] [] [] t19555 = true := by
  dsimp only [t19555, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t39397_ok,t39398_ok,t39399_ok,t39400_ok,t39401_ok,t39402_ok]
  decide +kernel
def t19554 : CertTree := (.branch false t39391 [(2,t39392),(4,t39393),(6,t39394),(7,t39395),(9,t39396)])
theorem t19554_ok : checkTreeNode 12 85 8 [4,1,0,7,0,6,0,0,2,0,3] [] [] t19554 = true := by
  dsimp only [t19554, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t39391_ok,t39392_ok,t39393_ok,t39394_ok,t39395_ok,t39396_ok]
  decide +kernel
def t19553 : CertTree := (.dual 9999 [(236,p 0x2e5a925d324e62268c41862082902),(236,p 0x2e5a925d324e61e68a41852082902),(473,p 0x2e5a924d320e61e58841842082102),(315,p 0x2e5a924d11ce61a58841842082102),(1338,p 0x2e52924cf1ce61a2108)] [])
theorem t19553_ok : checkTreeNode 12 85 8 [4,1,7,0,0,6,0,0,2,0,3] [] [] t19553 = true := by
  decide +kernel
def t19552 : CertTree := (.dual 48 [(2,p 0x5cb524bae49cc44f34518828c2),(1,p 0x5cb524ba641cc3cd2c418820c2),(2,p 0x5cb524ba241cc3cd24418820c2),(3,p 0x5cb5248a239cc34b1c318818c2),(1,p 0x16a5111ce7162108)] [])
theorem t19552_ok : checkTreeNode 12 85 8 [4,1,0,0,0,6,0,0,2,0,3] [7] [] t19552 = true := by
  decide +kernel
def t19551 : CertTree := (.dual 2 [(1,p 0x133c631848e18c4),(1,p 0x3c63182108)] [])
theorem t19551_ok : checkTreeNode 12 85 8 [4,1,0,0,6,0,0,0,2,7,3] [] [] t19551 = true := by
  decide +kernel
def t19550 : CertTree := (.dual 9999 [(714,p 0x2e5a922d482e992628f34618828c2),(715,p 0x2e5a9229482268c628b1c318818c2)] [])
theorem t19550_ok : checkTreeNode 12 85 8 [4,1,0,0,6,0,0,7,2,0,3] [] [] t19550 = true := by
  decide +kernel
def t19549 : CertTree := (.branch false t39385 [(2,t39386),(3,t39387),(5,t39388),(7,t39389),(9,t39390)])
theorem t19549_ok : checkTreeNode 12 85 8 [4,1,0,0,6,0,7,0,2,0,3] [] [] t19549 = true := by
  dsimp only [t19549, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t39385_ok,t39386_ok,t39387_ok,t39388_ok,t39389_ok,t39390_ok]
  decide +kernel
def t19548 : CertTree := (.dual 16 [(1,p 0x2e5a925d724e612728f34618828c2),(1,p 0x172d492678e730b1c318818c2),(1,p 0xb96a4933c739858e18c4)] [])
theorem t19548_ok : checkTreeNode 12 85 8 [4,1,0,0,6,7,0,0,2,0,3] [] [] t19548 = true := by
  decide +kernel
def t19547 : CertTree := (.branch false t39379 [(2,t39380),(5,t39381),(6,t39382),(7,t39383),(9,t39384)])
theorem t19547_ok : checkTreeNode 12 85 8 [4,1,0,7,6,0,0,0,2,0,3] [] [] t19547 = true := by
  dsimp only [t19547, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t39379_ok,t39380_ok,t39381_ok,t39382_ok,t39383_ok,t39384_ok]
  decide +kernel
def t19546 : CertTree := (.dual 10002 [(833,p 0x2e5a925d54c731468a41852082902),(209,p 0x2e5a924d33c731468a41852082102),(833,p 0x2e5a924cf3c63142108),(625,p 0x1e318c)] [])
theorem t19546_ok : checkTreeNode 12 85 8 [4,1,7,0,6,0,0,0,2,0,3] [] [] t19546 = true := by
  decide +kernel
def t19545 : CertTree := (.dual 48 [(2,p 0x5cb524bae990628f34518828c2),(1,p 0x5cb524ba688e628d2c418820c2),(2,p 0x5cb524ba288e628d24418820c2),(3,p 0x5cb5248a278c628b1c318818c2),(1,p 0x16a5113c63182108)] [])
theorem t19545_ok : checkTreeNode 12 85 8 [4,1,0,0,6,0,0,0,2,0,3] [7] [] t19545 = true := by
  decide +kernel
def t8973 : CertTree := (.branch false t19552 [(2,t19553),(3,t19554),(4,t19555),(6,t19556),(7,t19557),(9,t19558)])
theorem t8973_ok : checkTreeNode 12 85 7 [4,1,0,0,0,6,0,0,2,0,3] [] [] t8973 = true := by
  dsimp only [t8973, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t19552_ok,t19553_ok,t19554_ok,t19555_ok,t19556_ok,t19557_ok,t19558_ok]
  decide +kernel
def t8972 : CertTree := (.branch false t19545 [(2,t19546),(3,t19547),(5,t19548),(6,t19549),(7,t19550),(9,t19551)])
theorem t8972_ok : checkTreeNode 12 85 7 [4,1,0,0,6,0,0,0,2,0,3] [] [] t8972 = true := by
  dsimp only [t8972, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t19545_ok,t19546_ok,t19547_ok,t19548_ok,t19549_ok,t19550_ok,t19551_ok]
  decide +kernel
end Pure12L85
