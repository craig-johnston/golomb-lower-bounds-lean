import Pure11L72C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000

namespace Pure11L72
open LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge
open LeapsInBounds.Golomb
def t203904 : CertTree := (.conflictDup 4 6 7 10)
theorem t203904_ok : checkTreeNode 11 72 13 [2,3,0,1,9,12,4,7,8,6] [] [] t203904 = true := by
  decide +kernel
def t203903 : CertTree := (.conflictDup 1 3 7 9)
theorem t203903_ok : checkTreeNode 11 72 13 [2,3,12,1,9,0,4,7,8,6] [] [] t203903 = true := by
  decide +kernel
def t203902 : CertTree := (.dual 30 [(1,p 0x548314398834518828c2),(2,p 0x44731431882c418820c2),(2,p 0x1e318a1c318818c2),(1,p 0x318c)] [])
theorem t203902_ok : checkTreeNode 11 72 13 [2,3,0,1,9,0,4,7,8,6] [12] [] t203902 = true := by
  decide +kernel
def t178165 : CertTree := (.conflictDup 3 6 7 10)
theorem t178165_ok : checkTreeNode 11 72 12 [2,3,0,1,9,11,4,8,7,6] [] [] t178165 = true := by
  decide +kernel
def t178164 : CertTree := (.conflictDup 2 5 7 10)
theorem t178164_ok : checkTreeNode 11 72 12 [2,3,11,1,9,0,4,8,7,6] [] [] t178164 = true := by
  decide +kernel
def t178163 : CertTree := (.dual 30 [(1,p 0x548314398834518828c2),(2,p 0x44731431882c418820c2),(2,p 0x1e318a1c318818c2),(1,p 0x318c)] [])
theorem t178163_ok : checkTreeNode 11 72 12 [2,3,0,1,9,0,4,8,7,6] [11] [] t178163 = true := by
  decide +kernel
def t178162 : CertTree := (.conflictDup 3 6 7 9)
theorem t178162_ok : checkTreeNode 11 72 12 [2,3,0,1,9,8,4,11,7,6] [] [] t178162 = true := by
  decide +kernel
def t178161 : CertTree := (.conflictDup 2 4 5 7)
theorem t178161_ok : checkTreeNode 11 72 12 [2,3,11,1,9,8,4,0,7,6] [] [] t178161 = true := by
  decide +kernel
def t178160 : CertTree := (.dual 30 [(1,p 0xa94838a418420a34518828c2),(2,p 0x54a41c420c2c418820c2),(2,p 0x52101c318818c2)] [])
theorem t178160_ok : checkTreeNode 11 72 12 [2,3,0,1,9,8,4,0,7,6] [11] [] t178160 = true := by
  decide +kernel
def t178159 : CertTree := (.conflictDup 4 7 7 10)
theorem t178159_ok : checkTreeNode 11 72 12 [2,3,0,1,8,11,4,10,7,6] [] [] t178159 = true := by
  decide +kernel
def t178158 : CertTree := (.conflictDup 1 5 7 10)
theorem t178158_ok : checkTreeNode 11 72 12 [2,3,11,1,8,0,4,10,7,6] [] [] t178158 = true := by
  decide +kernel
def t178157 : CertTree := (.dual 30 [(1,p 0x548314398834518828c2),(2,p 0x44731431882c418820c2),(2,p 0x1e318a1c318818c2),(1,p 0x318c)] [])
theorem t178157_ok : checkTreeNode 11 72 12 [2,3,0,1,8,0,4,10,7,6] [11] [] t178157 = true := by
  decide +kernel
def t178156 : CertTree := (.conflictDup 4 6 7 9)
theorem t178156_ok : checkTreeNode 11 72 12 [2,3,0,1,8,10,4,11,7,6] [] [] t178156 = true := by
  decide +kernel
def t178155 : CertTree := (.conflictDup 1 3 5 7)
theorem t178155_ok : checkTreeNode 11 72 12 [2,3,11,1,8,10,4,0,7,6] [] [] t178155 = true := by
  decide +kernel
def t178154 : CertTree := (.dual 30 [(1,p 0xa94838a418420a34518828c2),(2,p 0x54a41c420c2c418820c2),(2,p 0x52101c318818c2)] [])
theorem t178154_ok : checkTreeNode 11 72 12 [2,3,0,1,8,10,4,0,7,6] [11] [] t178154 = true := by
  decide +kernel
def t178153 : CertTree := (.branch false t203902 [(2,t203903),(5,t203904)])
theorem t178153_ok : checkTreeNode 11 72 12 [2,3,0,1,9,0,4,7,8,6] [] [] t178153 = true := by
  dsimp only [t178153, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t203902_ok,t203903_ok,t203904_ok]
  decide +kernel
def t178152 : CertTree := (.conflictDup 3 6 7 10)
theorem t178152_ok : checkTreeNode 11 72 12 [2,3,0,1,9,11,4,8,6,7] [] [] t178152 = true := by
  decide +kernel
def t178151 : CertTree := (.conflictDup 2 5 7 10)
theorem t178151_ok : checkTreeNode 11 72 12 [2,3,11,1,9,0,4,8,6,7] [] [] t178151 = true := by
  decide +kernel
def t178150 : CertTree := (.dual 30 [(1,p 0x548314398834518828c2),(2,p 0x44731431882c418820c2),(2,p 0x1e318a1c318818c2),(1,p 0x318c)] [])
theorem t178150_ok : checkTreeNode 11 72 12 [2,3,0,1,9,0,4,8,6,7] [11] [] t178150 = true := by
  decide +kernel
def t178149 : CertTree := (.conflictDup 4 6 7 9)
theorem t178149_ok : checkTreeNode 11 72 12 [2,3,0,1,9,8,4,11,6,7] [] [] t178149 = true := by
  decide +kernel
def t178148 : CertTree := (.conflictDup 2 4 5 7)
theorem t178148_ok : checkTreeNode 11 72 12 [2,3,11,1,9,8,4,0,6,7] [] [] t178148 = true := by
  decide +kernel
def t178147 : CertTree := (.dual 30 [(1,p 0xa94838a418420a34518828c2),(2,p 0x54a41c420c2c418820c2),(2,p 0x52101c318818c2)] [])
theorem t178147_ok : checkTreeNode 11 72 12 [2,3,0,1,9,8,4,0,6,7] [11] [] t178147 = true := by
  decide +kernel
def t144269 : CertTree := (.branch false t178163 [(2,t178164),(5,t178165)])
theorem t144269_ok : checkTreeNode 11 72 11 [2,3,0,1,9,0,4,8,7,6] [] [] t144269 = true := by
  dsimp only [t144269, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t178163_ok,t178164_ok,t178165_ok]
  decide +kernel
def t144268 : CertTree := (.branch false t178160 [(2,t178161),(7,t178162)])
theorem t144268_ok : checkTreeNode 11 72 11 [2,3,0,1,9,8,4,0,7,6] [] [] t144268 = true := by
  dsimp only [t144268, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t178160_ok,t178161_ok,t178162_ok]
  decide +kernel
def t144267 : CertTree := (.branch false t178157 [(2,t178158),(5,t178159)])
theorem t144267_ok : checkTreeNode 11 72 11 [2,3,0,1,8,0,4,10,7,6] [] [] t144267 = true := by
  dsimp only [t144267, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t178157_ok,t178158_ok,t178159_ok]
  decide +kernel
def t144266 : CertTree := (.branch false t178154 [(2,t178155),(7,t178156)])
theorem t144266_ok : checkTreeNode 11 72 11 [2,3,0,1,8,10,4,0,7,6] [] [] t144266 = true := by
  dsimp only [t144266, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t178154_ok,t178155_ok,t178156_ok]
  decide +kernel
def t144265 : CertTree := (.conflictDup 1 3 8 10)
theorem t144265_ok : checkTreeNode 11 72 11 [2,3,10,1,8,0,4,0,7,6] [] [] t144265 = true := by
  decide +kernel
def t144264 : CertTree := (.dual 30 [(1,p 0x2a520e548314398834518828c2),(2,p 0x2a520e44731431882c418820c2),(2,p 0x29081e318a1c318818c2),(1,p 0x318c)] [])
theorem t144264_ok : checkTreeNode 11 72 11 [2,3,0,1,8,0,4,0,7,6] [10] [] t144264 = true := by
  decide +kernel
def t144263 : CertTree := (.advance 6 8 t178153)
theorem t144263_ok : checkTreeNode 11 72 11 [2,3,0,1,9,0,4,7,8,6] [] [] t144263 = true := by
  dsimp only [t144263, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t178153_ok]
  decide +kernel
def t144262 : CertTree := (.branch false t178150 [(2,t178151),(5,t178152)])
theorem t144262_ok : checkTreeNode 11 72 11 [2,3,0,1,9,0,4,8,6,7] [] [] t144262 = true := by
  dsimp only [t144262, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t178150_ok,t178151_ok,t178152_ok]
  decide +kernel
def t144261 : CertTree := (.branch false t178147 [(2,t178148),(7,t178149)])
theorem t144261_ok : checkTreeNode 11 72 11 [2,3,0,1,9,8,4,0,6,7] [] [] t144261 = true := by
  dsimp only [t144261, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t178147_ok,t178148_ok,t178149_ok]
  decide +kernel
def t144260 : CertTree := (.conflictDup 4 7 7 10)
theorem t144260_ok : checkTreeNode 11 72 11 [2,3,0,1,10,4,8,9,7,6] [] [] t144260 = true := by
  decide +kernel
def t144259 : CertTree := (.conflictDup 1 3 8 10)
theorem t144259_ok : checkTreeNode 11 72 11 [2,3,10,1,0,4,8,9,7,6] [] [] t144259 = true := by
  decide +kernel
def t144258 : CertTree := (.dual 30 [(1,p 0x22394834518828c2),(2,p 0x1e31482c418820c2),(2,p 0x1a29481c318818c2),(1,p 0x294a)] [])
theorem t144258_ok : checkTreeNode 11 72 11 [2,3,0,1,0,4,8,9,7,6] [10] [] t144258 = true := by
  decide +kernel
def t144257 : CertTree := (.conflictDup 4 6 8 10)
theorem t144257_ok : checkTreeNode 11 72 11 [2,3,0,1,10,4,9,7,8,6] [] [] t144257 = true := by
  decide +kernel
def t144256 : CertTree := (.conflictDup 1 4 8 10)
theorem t144256_ok : checkTreeNode 11 72 11 [2,3,10,1,0,4,9,7,8,6] [] [] t144256 = true := by
  decide +kernel
def t144255 : CertTree := (.dual 30 [(1,p 0x22394834518828c2),(2,p 0x1e31482c418820c2),(2,p 0x1a29481c318818c2),(1,p 0x294a)] [])
theorem t144255_ok : checkTreeNode 11 72 11 [2,3,0,1,0,4,9,7,8,6] [10] [] t144255 = true := by
  decide +kernel
def t144254 : CertTree := (.conflictDup 4 6 8 10)
theorem t144254_ok : checkTreeNode 11 72 11 [2,3,0,1,10,4,7,9,8,6] [] [] t144254 = true := by
  decide +kernel
def t144253 : CertTree := (.conflictDup 1 4 8 10)
theorem t144253_ok : checkTreeNode 11 72 11 [2,3,10,1,0,4,7,9,8,6] [] [] t144253 = true := by
  decide +kernel
def t144252 : CertTree := (.dual 30 [(1,p 0x22394834518828c2),(2,p 0x1e31482c418820c2),(2,p 0x1a29481c318818c2),(1,p 0x294a)] [])
theorem t144252_ok : checkTreeNode 11 72 11 [2,3,0,1,0,4,7,9,8,6] [10] [] t144252 = true := by
  decide +kernel
def t144251 : CertTree := (.conflictDup 4 7 7 10)
theorem t144251_ok : checkTreeNode 11 72 11 [2,3,0,1,10,4,8,9,6,7] [] [] t144251 = true := by
  decide +kernel
def t144250 : CertTree := (.conflictDup 1 3 8 10)
theorem t144250_ok : checkTreeNode 11 72 11 [2,3,10,1,0,4,8,9,6,7] [] [] t144250 = true := by
  decide +kernel
def t144249 : CertTree := (.dual 30 [(1,p 0x22394834518828c2),(2,p 0x1e31482c418820c2),(2,p 0x1a29481c318818c2),(1,p 0x294a)] [])
theorem t144249_ok : checkTreeNode 11 72 11 [2,3,0,1,0,4,8,9,6,7] [10] [] t144249 = true := by
  decide +kernel
def t104913 : CertTree := (.conflictDup 5 7 8 10)
theorem t104913_ok : checkTreeNode 11 72 10 [2,3,0,1,0,9,4,8,7,6] [] [] t104913 = true := by
  decide +kernel
def t104912 : CertTree := (.advance 3 5 t144269)
theorem t104912_ok : checkTreeNode 11 72 10 [2,3,0,1,9,0,4,8,7,6] [] [] t104912 = true := by
  dsimp only [t104912, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t144269_ok]
  decide +kernel
def t104911 : CertTree := (.conflictDup 1 4 8 10)
theorem t104911_ok : checkTreeNode 11 72 10 [2,3,9,1,0,0,4,8,7,6] [] [] t104911 = true := by
  decide +kernel
def t104910 : CertTree := (.dual 30 [(1,p 0xaa2394834518828c2),(2,p 0x89e31482c418820c2),(2,p 0x79a29481c318818c2),(1,p 0x1a294a)] [])
theorem t104910_ok : checkTreeNode 11 72 10 [2,3,0,1,0,0,4,8,7,6] [9] [] t104910 = true := by
  decide +kernel
def t104909 : CertTree := (.conflictDup 6 8 8 10)
theorem t104909_ok : checkTreeNode 11 72 10 [2,3,0,1,0,8,4,9,7,6] [] [] t104909 = true := by
  decide +kernel
def t104908 : CertTree := (.advance 3 5 t144268)
theorem t104908_ok : checkTreeNode 11 72 10 [2,3,0,1,9,8,4,0,7,6] [] [] t104908 = true := by
  dsimp only [t104908, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t144268_ok]
  decide +kernel
def t104907 : CertTree := (.conflictDup 1 4 8 10)
theorem t104907_ok : checkTreeNode 11 72 10 [2,3,9,1,0,8,4,0,7,6] [] [] t104907 = true := by
  decide +kernel
def t104906 : CertTree := (.dual 30 [(1,p 0x2a520e290622394834518828c2),(2,p 0x2a520e21061e31482c418820c2),(2,p 0x29081a29481c318818c2),(1,p 0x294a)] [])
theorem t104906_ok : checkTreeNode 11 72 10 [2,3,0,1,0,8,4,0,7,6] [9] [] t104906 = true := by
  decide +kernel
def t104905 : CertTree := (.branch false t144264 [(2,t144265),(5,t144266),(7,t144267)])
theorem t104905_ok : checkTreeNode 11 72 10 [2,3,0,1,8,0,4,0,7,6] [] [] t104905 = true := by
  dsimp only [t104905, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t144264_ok,t144265_ok,t144266_ok,t144267_ok]
  decide +kernel
def t104904 : CertTree := (.dual 6 [(1,p 0x1e394824418820c2)] [])
theorem t104904_ok : checkTreeNode 11 72 10 [2,3,0,1,0,9,4,7,8,6] [] [] t104904 = true := by
  decide +kernel
def t104903 : CertTree := (.advance 3 5 t144263)
theorem t104903_ok : checkTreeNode 11 72 10 [2,3,0,1,9,0,4,7,8,6] [] [] t104903 = true := by
  dsimp only [t104903, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t144263_ok]
  decide +kernel
def t104902 : CertTree := (.conflictDup 0 3 8 10)
theorem t104902_ok : checkTreeNode 11 72 10 [2,3,9,1,0,0,4,7,8,6] [] [] t104902 = true := by
  decide +kernel
def t104901 : CertTree := (.dual 30 [(1,p 0xaa2394834518828c2),(2,p 0x89e31482c418820c2),(2,p 0x79a29481c318818c2),(1,p 0x1a294a)] [])
theorem t104901_ok : checkTreeNode 11 72 10 [2,3,0,1,0,0,4,7,8,6] [9] [] t104901 = true := by
  decide +kernel
def t104900 : CertTree := (.dual 6 [(1,p 0x1e394824418820c2)] [])
theorem t104900_ok : checkTreeNode 11 72 10 [2,3,0,1,0,7,4,9,8,6] [] [] t104900 = true := by
  decide +kernel
def t104899 : CertTree := (.dual 10 [(1,p 0x152907128308414420834518828c2)] [])
theorem t104899_ok : checkTreeNode 11 72 10 [2,3,0,1,9,7,4,0,8,6] [] [] t104899 = true := by
  decide +kernel
def t104898 : CertTree := (.conflictDup 0 3 8 10)
theorem t104898_ok : checkTreeNode 11 72 10 [2,3,9,1,0,7,4,0,8,6] [] [] t104898 = true := by
  decide +kernel
def t104897 : CertTree := (.dual 30 [(1,p 0x2a520e290622394834518828c2),(2,p 0x2a520e21061e31482c418820c2),(2,p 0x29081a29481c318818c2),(1,p 0x294a)] [])
theorem t104897_ok : checkTreeNode 11 72 10 [2,3,0,1,0,7,4,0,8,6] [9] [] t104897 = true := by
  decide +kernel
def t104896 : CertTree := (.conflictDup 5 7 8 10)
theorem t104896_ok : checkTreeNode 11 72 10 [2,3,0,1,0,9,4,8,6,7] [] [] t104896 = true := by
  decide +kernel
def t104895 : CertTree := (.advance 3 5 t144262)
theorem t104895_ok : checkTreeNode 11 72 10 [2,3,0,1,9,0,4,8,6,7] [] [] t104895 = true := by
  dsimp only [t104895, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t144262_ok]
  decide +kernel
def t104894 : CertTree := (.conflictDup 1 4 8 10)
theorem t104894_ok : checkTreeNode 11 72 10 [2,3,9,1,0,0,4,8,6,7] [] [] t104894 = true := by
  decide +kernel
def t104893 : CertTree := (.dual 30 [(1,p 0xaa2394834518828c2),(2,p 0x89e31482c418820c2),(2,p 0x79a29481c318818c2),(1,p 0x1a294a)] [])
theorem t104893_ok : checkTreeNode 11 72 10 [2,3,0,1,0,0,4,8,6,7] [9] [] t104893 = true := by
  decide +kernel
def t104892 : CertTree := (.conflictDup 6 8 8 10)
theorem t104892_ok : checkTreeNode 11 72 10 [2,3,0,1,0,8,4,9,6,7] [] [] t104892 = true := by
  decide +kernel
def t104891 : CertTree := (.advance 3 5 t144261)
theorem t104891_ok : checkTreeNode 11 72 10 [2,3,0,1,9,8,4,0,6,7] [] [] t104891 = true := by
  dsimp only [t104891, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t144261_ok]
  decide +kernel
def t104890 : CertTree := (.conflictDup 1 4 8 10)
theorem t104890_ok : checkTreeNode 11 72 10 [2,3,9,1,0,8,4,0,6,7] [] [] t104890 = true := by
  decide +kernel
def t104889 : CertTree := (.dual 30 [(1,p 0x2a520e290622394834518828c2),(2,p 0x2a520e21061e31482c418820c2),(2,p 0x29081a29481c318818c2),(1,p 0x294a)] [])
theorem t104889_ok : checkTreeNode 11 72 10 [2,3,0,1,0,8,4,0,6,7] [9] [] t104889 = true := by
  decide +kernel
def t104888 : CertTree := (.conflictDup 5 7 8 10)
theorem t104888_ok : checkTreeNode 11 72 10 [2,3,0,1,0,4,9,8,7,6] [] [] t104888 = true := by
  decide +kernel
def t104887 : CertTree := (.conflictDup 4 6 8 10)
theorem t104887_ok : checkTreeNode 11 72 10 [2,3,0,1,9,4,0,8,7,6] [] [] t104887 = true := by
  decide +kernel
def t104886 : CertTree := (.conflictDup 1 4 8 10)
theorem t104886_ok : checkTreeNode 11 72 10 [2,3,9,1,0,4,0,8,7,6] [] [] t104886 = true := by
  decide +kernel
def t104885 : CertTree := (.dual 30 [(1,p 0x1528e622394834518828c2),(2,p 0x1520e61e31482c418820c2),(2,p 0xf1ce61a29481c318818c2),(1,p 0x739c294a)] [])
theorem t104885_ok : checkTreeNode 11 72 10 [2,3,0,1,0,4,0,8,7,6] [9] [] t104885 = true := by
  decide +kernel
def t104884 : CertTree := (.branch false t144258 [(2,t144259),(4,t144260)])
theorem t104884_ok : checkTreeNode 11 72 10 [2,3,0,1,0,4,8,9,7,6] [] [] t104884 = true := by
  dsimp only [t104884, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t144258_ok,t144259_ok,t144260_ok]
  decide +kernel
def t104883 : CertTree := (.conflictDup 4 6 8 10)
theorem t104883_ok : checkTreeNode 11 72 10 [2,3,0,1,9,4,8,0,7,6] [] [] t104883 = true := by
  decide +kernel
def t104882 : CertTree := (.conflictDup 1 4 8 10)
theorem t104882_ok : checkTreeNode 11 72 10 [2,3,9,1,0,4,8,0,7,6] [] [] t104882 = true := by
  decide +kernel
def t104881 : CertTree := (.dual 30 [(1,p 0x2a520e290622394834518828c2),(2,p 0x2a520e21061e31482c418820c2),(2,p 0x29081a29481c318818c2),(1,p 0x294a)] [])
theorem t104881_ok : checkTreeNode 11 72 10 [2,3,0,1,0,4,8,0,7,6] [9] [] t104881 = true := by
  decide +kernel
def t104880 : CertTree := (.branch false t144255 [(2,t144256),(4,t144257)])
theorem t104880_ok : checkTreeNode 11 72 10 [2,3,0,1,0,4,9,7,8,6] [] [] t104880 = true := by
  dsimp only [t104880, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t144255_ok,t144256_ok,t144257_ok]
  decide +kernel
def t104879 : CertTree := (.conflictDup 3 6 8 10)
theorem t104879_ok : checkTreeNode 11 72 10 [2,3,0,1,9,4,0,7,8,6] [] [] t104879 = true := by
  decide +kernel
def t104878 : CertTree := (.conflictDup 0 3 8 10)
theorem t104878_ok : checkTreeNode 11 72 10 [2,3,9,1,0,4,0,7,8,6] [] [] t104878 = true := by
  decide +kernel
def t104877 : CertTree := (.dual 30 [(1,p 0x1528e622394834518828c2),(2,p 0x1520e61e31482c418820c2),(2,p 0xf1ce61a29481c318818c2),(1,p 0x739c294a)] [])
theorem t104877_ok : checkTreeNode 11 72 10 [2,3,0,1,0,4,0,7,8,6] [9] [] t104877 = true := by
  decide +kernel
def t104876 : CertTree := (.conflictDup 6 8 8 10)
theorem t104876_ok : checkTreeNode 11 72 10 [2,3,0,1,0,4,8,7,9,6] [] [] t104876 = true := by
  decide +kernel
def t104875 : CertTree := (.dual 10000 [(833,p 0xa94940a49c524c2c518820c2),(556,p 0x54a4a0524e24418820c2)] [])
theorem t104875_ok : checkTreeNode 11 72 10 [2,3,0,1,9,4,8,7,0,6] [] [] t104875 = true := by
  decide +kernel
def t104874 : CertTree := (.conflictDup 0 4 6 8)
theorem t104874_ok : checkTreeNode 11 72 10 [2,3,9,1,0,4,8,7,0,6] [] [] t104874 = true := by
  decide +kernel
def t104873 : CertTree := (.dual 30 [(1,p 0x54a4a0524e292622394834518828c2),(2,p 0x2a525029271e31482c418820c2),(2,p 0x1529281a29481c318818c2),(1,p 0xa4a4294a)] [])
theorem t104873_ok : checkTreeNode 11 72 10 [2,3,0,1,0,4,8,7,0,6] [9] [] t104873 = true := by
  decide +kernel
def t104872 : CertTree := (.branch false t144252 [(2,t144253),(4,t144254)])
theorem t104872_ok : checkTreeNode 11 72 10 [2,3,0,1,0,4,7,9,8,6] [] [] t104872 = true := by
  dsimp only [t104872, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t144252_ok,t144253_ok,t144254_ok]
  decide +kernel
def t104871 : CertTree := (.conflictDup 3 6 8 10)
theorem t104871_ok : checkTreeNode 11 72 10 [2,3,0,1,9,4,7,0,8,6] [] [] t104871 = true := by
  decide +kernel
def t104870 : CertTree := (.conflictDup 0 3 8 10)
theorem t104870_ok : checkTreeNode 11 72 10 [2,3,9,1,0,4,7,0,8,6] [] [] t104870 = true := by
  decide +kernel
def t104869 : CertTree := (.dual 30 [(1,p 0x2a520e290622394834518828c2),(2,p 0x2a520e21061e31482c418820c2),(2,p 0x29081a29481c318818c2),(1,p 0x294a)] [])
theorem t104869_ok : checkTreeNode 11 72 10 [2,3,0,1,0,4,7,0,8,6] [9] [] t104869 = true := by
  decide +kernel
def t104868 : CertTree := (.conflictDup 6 8 8 10)
theorem t104868_ok : checkTreeNode 11 72 10 [2,3,0,1,0,4,7,8,9,6] [] [] t104868 = true := by
  decide +kernel
def t104867 : CertTree := (.dual 30 [(1,p 0xa94940a49c524c34518828c2),(2,p 0x54a4a0524e2c418820c2),(2,p 0x2a52501c318818c2),(1,p 0x5252)] [])
theorem t104867_ok : checkTreeNode 11 72 10 [2,3,0,1,9,4,7,8,0,6] [] [] t104867 = true := by
  decide +kernel
def t104866 : CertTree := (.conflictDup 0 4 6 8)
theorem t104866_ok : checkTreeNode 11 72 10 [2,3,9,1,0,4,7,8,0,6] [] [] t104866 = true := by
  decide +kernel
def t104865 : CertTree := (.dual 30 [(1,p 0x54a4a0524e292622394834518828c2),(2,p 0x2a525029271e31482c418820c2),(2,p 0x1529281a29481c318818c2),(1,p 0xa4a4294a)] [])
theorem t104865_ok : checkTreeNode 11 72 10 [2,3,0,1,0,4,7,8,0,6] [9] [] t104865 = true := by
  decide +kernel
def t104864 : CertTree := (.conflictDup 5 7 8 10)
theorem t104864_ok : checkTreeNode 11 72 10 [2,3,0,1,0,4,9,8,6,7] [] [] t104864 = true := by
  decide +kernel
def t104863 : CertTree := (.conflictDup 4 6 8 10)
theorem t104863_ok : checkTreeNode 11 72 10 [2,3,0,1,9,4,0,8,6,7] [] [] t104863 = true := by
  decide +kernel
def t104862 : CertTree := (.conflictDup 1 4 8 10)
theorem t104862_ok : checkTreeNode 11 72 10 [2,3,9,1,0,4,0,8,6,7] [] [] t104862 = true := by
  decide +kernel
def t104861 : CertTree := (.dual 30 [(1,p 0x1528e622394834518828c2),(2,p 0x1520e61e31482c418820c2),(2,p 0xf1ce61a29481c318818c2),(1,p 0x739c294a)] [])
theorem t104861_ok : checkTreeNode 11 72 10 [2,3,0,1,0,4,0,8,6,7] [9] [] t104861 = true := by
  decide +kernel
def t104860 : CertTree := (.branch false t144249 [(2,t144250),(4,t144251)])
theorem t104860_ok : checkTreeNode 11 72 10 [2,3,0,1,0,4,8,9,6,7] [] [] t104860 = true := by
  dsimp only [t104860, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t144249_ok,t144250_ok,t144251_ok]
  decide +kernel
def t104859 : CertTree := (.conflictDup 4 6 8 10)
theorem t104859_ok : checkTreeNode 11 72 10 [2,3,0,1,9,4,8,0,6,7] [] [] t104859 = true := by
  decide +kernel
def t104858 : CertTree := (.conflictDup 1 4 8 10)
theorem t104858_ok : checkTreeNode 11 72 10 [2,3,9,1,0,4,8,0,6,7] [] [] t104858 = true := by
  decide +kernel
def t104857 : CertTree := (.dual 30 [(1,p 0x2a520e290622394834518828c2),(2,p 0x2a520e21061e31482c418820c2),(2,p 0x29081a29481c318818c2),(1,p 0x294a)] [])
theorem t104857_ok : checkTreeNode 11 72 10 [2,3,0,1,0,4,8,0,6,7] [9] [] t104857 = true := by
  decide +kernel
def t104856 : CertTree := (.conflictDup 5 7 7 9)
theorem t104856_ok : checkTreeNode 11 72 10 [2,3,0,1,0,4,9,7,6,8] [] [] t104856 = true := by
  decide +kernel
def t104855 : CertTree := (.conflictDup 3 6 8 10)
theorem t104855_ok : checkTreeNode 11 72 10 [2,3,0,1,9,4,0,7,6,8] [] [] t104855 = true := by
  decide +kernel
def t104854 : CertTree := (.conflictDup 0 3 8 10)
theorem t104854_ok : checkTreeNode 11 72 10 [2,3,9,1,0,4,0,7,6,8] [] [] t104854 = true := by
  decide +kernel
def t104853 : CertTree := (.dual 30 [(1,p 0x1528e622394834518828c2),(2,p 0x1520e61e31482c418820c2),(2,p 0xf1ce61a29481c318818c2),(1,p 0x739c294a)] [])
theorem t104853_ok : checkTreeNode 11 72 10 [2,3,0,1,0,4,0,7,6,8] [9] [] t104853 = true := by
  decide +kernel
def t104852 : CertTree := (.conflictDup 6 8 8 10)
theorem t104852_ok : checkTreeNode 11 72 10 [2,3,0,1,0,4,9,6,8,7] [] [] t104852 = true := by
  decide +kernel
def t104851 : CertTree := (.conflictDup 3 6 7 9)
theorem t104851_ok : checkTreeNode 11 72 10 [2,3,0,1,9,4,0,6,8,7] [] [] t104851 = true := by
  decide +kernel
def t104850 : CertTree := (.conflictDup 0 4 8 10)
theorem t104850_ok : checkTreeNode 11 72 10 [2,3,9,1,0,4,0,6,8,7] [] [] t104850 = true := by
  decide +kernel
def t104849 : CertTree := (.dual 30 [(1,p 0x1528e622394834518828c2),(2,p 0x1520e61e31482c418820c2),(2,p 0xf1ce61a29481c318818c2),(1,p 0x739c294a)] [])
theorem t104849_ok : checkTreeNode 11 72 10 [2,3,0,1,0,4,0,6,8,7] [9] [] t104849 = true := by
  decide +kernel
def t65965 : CertTree := (.branch false t104910 [(2,t104911),(4,t104912),(5,t104913)])
theorem t65965_ok : checkTreeNode 11 72 9 [2,3,0,1,0,0,4,8,7,6] [] [] t65965 = true := by
  dsimp only [t65965, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t104910_ok,t104911_ok,t104912_ok,t104913_ok]
  decide +kernel
def t65964 : CertTree := (.branch false t104906 [(2,t104907),(4,t104908),(7,t104909)])
theorem t65964_ok : checkTreeNode 11 72 9 [2,3,0,1,0,8,4,0,7,6] [] [] t65964 = true := by
  dsimp only [t65964, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t104906_ok,t104907_ok,t104908_ok,t104909_ok]
  decide +kernel
def t65963 : CertTree := (.advance 3 5 t104905)
theorem t65963_ok : checkTreeNode 11 72 9 [2,3,0,1,8,0,4,0,7,6] [] [] t65963 = true := by
  dsimp only [t65963, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t104905_ok]
  decide +kernel
def t65962 : CertTree := (.conflictDup 0 3 8 10)
theorem t65962_ok : checkTreeNode 11 72 9 [2,3,8,1,0,0,4,0,7,6] [] [] t65962 = true := by
  decide +kernel
def t65961 : CertTree := (.dual 30 [(1,p 0x54a41caa2394834518828c2),(2,p 0x54a41c89e31482c418820c2),(2,p 0xa42079a29481c318818c2),(1,p 0x1a294a)] [])
theorem t65961_ok : checkTreeNode 11 72 9 [2,3,0,1,0,0,4,0,7,6] [8] [] t65961 = true := by
  decide +kernel
def t65960 : CertTree := (.branch false t104901 [(2,t104902),(4,t104903),(5,t104904)])
theorem t65960_ok : checkTreeNode 11 72 9 [2,3,0,1,0,0,4,7,8,6] [] [] t65960 = true := by
  dsimp only [t65960, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t104901_ok,t104902_ok,t104903_ok,t104904_ok]
  decide +kernel
def t65959 : CertTree := (.dual 10002 [(294,p 0x54a4a0524e292622414834518828c2),(882,p 0x54a4a0524e25261e394824418820c2),(295,p 0x2a525025271a314824418820c2)] [])
theorem t65959_ok : checkTreeNode 11 72 9 [2,3,0,1,0,8,4,7,0,6] [] [] t65959 = true := by
  decide +kernel
def t65958 : CertTree := (.dual 16 [(1,p 0x54a4a0524e4c831441882c518828c2),(1,p 0x54a4a0524e44731431882c418820c2),(3,p 0x4a52)] [])
theorem t65958_ok : checkTreeNode 11 72 9 [2,3,0,1,8,0,4,7,0,6] [] [] t65958 = true := by
  decide +kernel
def t65957 : CertTree := (.conflictDup 1 3 6 8)
theorem t65957_ok : checkTreeNode 11 72 9 [2,3,8,1,0,0,4,7,0,6] [] [] t65957 = true := by
  decide +kernel
def t65956 : CertTree := (.dual 30 [(1,p 0xa94940a49caa2394834518828c2),(2,p 0xa94940a49c89e31482c418820c2),(2,p 0x54a4a079a29481c318818c2),(1,p 0x29291a294a)] [])
theorem t65956_ok : checkTreeNode 11 72 9 [2,3,0,1,0,0,4,7,0,6] [8] [] t65956 = true := by
  decide +kernel
def t65955 : CertTree := (.branch false t104897 [(2,t104898),(4,t104899),(7,t104900)])
theorem t65955_ok : checkTreeNode 11 72 9 [2,3,0,1,0,7,4,0,8,6] [] [] t65955 = true := by
  dsimp only [t65955, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t104897_ok,t104898_ok,t104899_ok,t104900_ok]
  decide +kernel
def t65954 : CertTree := (.dual 10002 [(294,p 0x54a4a0524e292622414834518828c2),(882,p 0x54a4a0524e25261e394824418820c2),(295,p 0x2a525025271a314824418820c2)] [])
theorem t65954_ok : checkTreeNode 11 72 9 [2,3,0,1,0,7,4,8,0,6] [] [] t65954 = true := by
  decide +kernel
def t65953 : CertTree := (.dual 10 [(1,p 0x2aa94838a418420a34518828c2),(2,p 0x4a52)] [])
theorem t65953_ok : checkTreeNode 11 72 9 [2,3,0,1,8,7,4,0,0,6] [] [] t65953 = true := by
  decide +kernel
def t65952 : CertTree := (.conflictDup 1 3 5 7)
theorem t65952_ok : checkTreeNode 11 72 9 [2,3,8,1,0,7,4,0,0,6] [] [] t65952 = true := by
  decide +kernel
def t65951 : CertTree := (.dual 30 [(1,p 0xaaa520e290622394834518828c2),(2,p 0xaaa520e21061e31482c418820c2),(2,p 0x1529081a29481c318818c2),(1,p 0xa4a4294a)] [])
theorem t65951_ok : checkTreeNode 11 72 9 [2,3,0,1,0,7,4,0,0,6] [8] [] t65951 = true := by
  decide +kernel
def t65950 : CertTree := (.branch false t104893 [(2,t104894),(4,t104895),(5,t104896)])
theorem t65950_ok : checkTreeNode 11 72 9 [2,3,0,1,0,0,4,8,6,7] [] [] t65950 = true := by
  dsimp only [t65950, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t104893_ok,t104894_ok,t104895_ok,t104896_ok]
  decide +kernel
def t65949 : CertTree := (.branch false t104889 [(2,t104890),(4,t104891),(7,t104892)])
theorem t65949_ok : checkTreeNode 11 72 9 [2,3,0,1,0,8,4,0,6,7] [] [] t65949 = true := by
  dsimp only [t65949, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t104889_ok,t104890_ok,t104891_ok,t104892_ok]
  decide +kernel
def t65948 : CertTree := (.dual 10000 [(741,p 0x2a520e4c831441882c518828c2),(370,p 0x2a520e44731439882c518828c2)] [])
theorem t65948_ok : checkTreeNode 11 72 9 [2,3,0,1,8,0,4,0,6,7] [] [] t65948 = true := by
  decide +kernel
def t65947 : CertTree := (.conflictDup 0 3 8 10)
theorem t65947_ok : checkTreeNode 11 72 9 [2,3,8,1,0,0,4,0,6,7] [] [] t65947 = true := by
  decide +kernel
def t65946 : CertTree := (.dual 30 [(1,p 0x54a41caa2394834518828c2),(2,p 0x54a41c89e31482c418820c2),(2,p 0xa42079a29481c318818c2),(1,p 0x1a294a)] [])
theorem t65946_ok : checkTreeNode 11 72 9 [2,3,0,1,0,0,4,0,6,7] [8] [] t65946 = true := by
  decide +kernel
def t65945 : CertTree := (.branch false t104885 [(2,t104886),(4,t104887),(6,t104888)])
theorem t65945_ok : checkTreeNode 11 72 9 [2,3,0,1,0,4,0,8,7,6] [] [] t65945 = true := by
  dsimp only [t65945, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t104885_ok,t104886_ok,t104887_ok,t104888_ok]
  decide +kernel
def t65944 : CertTree := (.branch false t104881 [(2,t104882),(4,t104883),(7,t104884)])
theorem t65944_ok : checkTreeNode 11 72 9 [2,3,0,1,0,4,8,0,7,6] [] [] t65944 = true := by
  dsimp only [t65944, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t104881_ok,t104882_ok,t104883_ok,t104884_ok]
  decide +kernel
def t65943 : CertTree := (.conflictDup 3 6 8 10)
theorem t65943_ok : checkTreeNode 11 72 9 [2,3,0,1,8,4,0,0,7,6] [] [] t65943 = true := by
  decide +kernel
def t65942 : CertTree := (.conflictDup 0 3 8 10)
theorem t65942_ok : checkTreeNode 11 72 9 [2,3,8,1,0,4,0,0,7,6] [] [] t65942 = true := by
  decide +kernel
def t65941 : CertTree := (.dual 30 [(1,p 0x55528e622394834518828c2),(2,p 0x55520e61e31482c418820c2),(2,p 0x54f1ce61a29481c318818c2),(1,p 0x739c294a)] [])
theorem t65941_ok : checkTreeNode 11 72 9 [2,3,0,1,0,4,0,0,7,6] [8] [] t65941 = true := by
  decide +kernel
def t65940 : CertTree := (.branch false t104877 [(2,t104878),(4,t104879),(6,t104880)])
theorem t65940_ok : checkTreeNode 11 72 9 [2,3,0,1,0,4,0,7,8,6] [] [] t65940 = true := by
  dsimp only [t65940, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t104877_ok,t104878_ok,t104879_ok,t104880_ok]
  decide +kernel
def t65939 : CertTree := (.branch false t104873 [(2,t104874),(4,t104875),(8,t104876)])
theorem t65939_ok : checkTreeNode 11 72 9 [2,3,0,1,0,4,8,7,0,6] [] [] t65939 = true := by
  dsimp only [t65939, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t104873_ok,t104874_ok,t104875_ok,t104876_ok]
  decide +kernel
def t65938 : CertTree := (.dual 9998 [(833,p 0x54a4a0a92730839441c834618830c2),(4167,p 0x4a52)] [])
theorem t65938_ok : checkTreeNode 11 72 9 [2,3,0,1,8,4,0,7,0,6] [] [] t65938 = true := by
  decide +kernel
def t65937 : CertTree := (.dual 10000 [(833,p 0x2a525044839868c520528c2944),(1667,p 0xa94941120e61a2948)] [])
theorem t65937_ok : checkTreeNode 11 72 9 [2,3,8,1,0,4,0,7,0,6] [] [] t65937 = true := by
  decide +kernel
def t65936 : CertTree := (.dual 30 [(1,p 0xa94941528e622394834518828c2),(2,p 0xa94941520e61e31482c418820c2),(2,p 0xa94940f1ce61a29481c318818c2),(1,p 0x14948739c294a)] [])
theorem t65936_ok : checkTreeNode 11 72 9 [2,3,0,1,0,4,0,7,0,6] [8] [] t65936 = true := by
  decide +kernel
def t65935 : CertTree := (.branch false t104869 [(2,t104870),(4,t104871),(7,t104872)])
theorem t65935_ok : checkTreeNode 11 72 9 [2,3,0,1,0,4,7,0,8,6] [] [] t65935 = true := by
  dsimp only [t65935, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t104869_ok,t104870_ok,t104871_ok,t104872_ok]
  decide +kernel
def t65934 : CertTree := (.branch false t104865 [(2,t104866),(4,t104867),(8,t104868)])
theorem t65934_ok : checkTreeNode 11 72 9 [2,3,0,1,0,4,7,8,0,6] [] [] t65934 = true := by
  dsimp only [t65934, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t104865_ok,t104866_ok,t104867_ok,t104868_ok]
  decide +kernel
def t65933 : CertTree := (.dual 9997 [(476,p 0x555290714830941442083c718828c2),(476,p 0x2aa948389418420a2c518820c2),(2381,p 0x4a52)] [])
theorem t65933_ok : checkTreeNode 11 72 9 [2,3,0,1,8,4,7,0,0,6] [] [] t65933 = true := by
  decide +kernel
def t65932 : CertTree := (.conflictDup 1 3 5 7)
theorem t65932_ok : checkTreeNode 11 72 9 [2,3,8,1,0,4,7,0,0,6] [] [] t65932 = true := by
  decide +kernel
def t65931 : CertTree := (.dual 30 [(1,p 0xaaa520e290622394834518828c2),(2,p 0xaaa520e21061e31482c418820c2),(2,p 0x1529081a29481c318818c2),(1,p 0xa4a4294a)] [])
theorem t65931_ok : checkTreeNode 11 72 9 [2,3,0,1,0,4,7,0,0,6] [8] [] t65931 = true := by
  decide +kernel
def t65930 : CertTree := (.branch false t104861 [(2,t104862),(4,t104863),(6,t104864)])
theorem t65930_ok : checkTreeNode 11 72 9 [2,3,0,1,0,4,0,8,6,7] [] [] t65930 = true := by
  dsimp only [t65930, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t104861_ok,t104862_ok,t104863_ok,t104864_ok]
  decide +kernel
def t65929 : CertTree := (.branch false t104857 [(2,t104858),(4,t104859),(7,t104860)])
theorem t65929_ok : checkTreeNode 11 72 9 [2,3,0,1,0,4,8,0,6,7] [] [] t65929 = true := by
  dsimp only [t65929, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t104857_ok,t104858_ok,t104859_ok,t104860_ok]
  decide +kernel
def t65928 : CertTree := (.conflictDup 3 6 8 10)
theorem t65928_ok : checkTreeNode 11 72 9 [2,3,0,1,8,4,0,0,6,7] [] [] t65928 = true := by
  decide +kernel
def t65927 : CertTree := (.conflictDup 0 3 8 10)
theorem t65927_ok : checkTreeNode 11 72 9 [2,3,8,1,0,4,0,0,6,7] [] [] t65927 = true := by
  decide +kernel
def t65926 : CertTree := (.dual 30 [(1,p 0x55528e622394834518828c2),(2,p 0x55520e61e31482c418820c2),(2,p 0x54f1ce61a29481c318818c2),(1,p 0x739c294a)] [])
theorem t65926_ok : checkTreeNode 11 72 9 [2,3,0,1,0,4,0,0,6,7] [8] [] t65926 = true := by
  decide +kernel
def t65925 : CertTree := (.branch false t104853 [(2,t104854),(4,t104855),(6,t104856)])
theorem t65925_ok : checkTreeNode 11 72 9 [2,3,0,1,0,4,0,7,6,8] [] [] t65925 = true := by
  dsimp only [t65925, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t104853_ok,t104854_ok,t104855_ok,t104856_ok]
  decide +kernel
def t65924 : CertTree := (.dual 9999 [(667,p 0x54a524529029471e39482c518820c2),(666,p 0x54a524529029471e39482c418820c2),(4667,p 0x5294)] [])
theorem t65924_ok : checkTreeNode 11 72 9 [2,3,0,1,0,4,8,7,6,0] [] [] t65924 = true := by
  decide +kernel
def t65923 : CertTree := (.conflictDup 3 6 7 9)
theorem t65923_ok : checkTreeNode 11 72 9 [2,3,0,1,8,4,0,7,6,0] [] [] t65923 = true := by
  decide +kernel
def t65922 : CertTree := (.conflictDup 0 3 7 9)
theorem t65922_ok : checkTreeNode 11 72 9 [2,3,8,1,0,4,0,7,6,0] [] [] t65922 = true := by
  decide +kernel
def t65921 : CertTree := (.dual 30 [(1,p 0x15294914a41528e622394834518828c2),(2,p 0x15294914a41520e61e31482c418820c2),(2,p 0x15294914a40f1ce61a29481c318818c2),(1,p 0xa94a48739c294a),(9,p 0x5294)] [])
theorem t65921_ok : checkTreeNode 11 72 9 [2,3,0,1,0,4,0,7,6,0] [8] [] t65921 = true := by
  decide +kernel
def t65920 : CertTree := (.branch false t104849 [(2,t104850),(4,t104851),(6,t104852)])
theorem t65920_ok : checkTreeNode 11 72 9 [2,3,0,1,0,4,0,6,8,7] [] [] t65920 = true := by
  dsimp only [t65920, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t104849_ok,t104850_ok,t104851_ok,t104852_ok]
  decide +kernel
def t65919 : CertTree := (.dual 10002 [(294,p 0x54a4a0524e292622414834518828c2),(882,p 0x54a4a0524e25261e394824418820c2),(295,p 0x2a525025271a314824418820c2)] [])
theorem t65919_ok : checkTreeNode 11 72 9 [2,3,0,1,0,4,8,6,0,7] [] [] t65919 = true := by
  decide +kernel
def t65918 : CertTree := (.dual 9998 [(833,p 0x54a4a0a92730939441c834618830c2),(1667,p 0x264a50)] [])
theorem t65918_ok : checkTreeNode 11 72 9 [2,3,0,1,8,4,0,6,0,7] [] [] t65918 = true := by
  decide +kernel
def t65917 : CertTree := (.dual 30 [(1,p 0x54a4a0a9473111ca40c51852882942),(2,p 0x1529282a41cc3c62902946),(2,p 0xa94940f1ce61a2948),(1,p 0x14948739c294a)] [])
theorem t65917_ok : checkTreeNode 11 72 9 [2,3,8,1,0,4,0,6,0,7] [] [] t65917 = true := by
  decide +kernel
def t65916 : CertTree := (.dual 30 [(1,p 0xa94941528e622394834518828c2),(2,p 0xa94941520e61e31482c418820c2),(2,p 0xa94940f1ce61a29481c318818c2),(1,p 0x14948739c294a)] [])
theorem t65916_ok : checkTreeNode 11 72 9 [2,3,0,1,0,4,0,6,0,7] [8] [] t65916 = true := by
  decide +kernel
def t34889 : CertTree := (.branch false t65961 [(2,t65962),(4,t65963),(5,t65964),(7,t65965)])
theorem t34889_ok : checkTreeNode 11 72 8 [2,3,0,1,0,0,4,0,7,6] [] [] t34889 = true := by
  dsimp only [t34889, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t65961_ok,t65962_ok,t65963_ok,t65964_ok,t65965_ok]
  decide +kernel
def t34888 : CertTree := (.branch false t65956 [(2,t65957),(4,t65958),(5,t65959),(8,t65960)])
theorem t34888_ok : checkTreeNode 11 72 8 [2,3,0,1,0,0,4,7,0,6] [] [] t34888 = true := by
  dsimp only [t34888, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t65956_ok,t65957_ok,t65958_ok,t65959_ok,t65960_ok]
  decide +kernel
def t34887 : CertTree := (.branch false t65951 [(2,t65952),(4,t65953),(7,t65954),(8,t65955)])
theorem t34887_ok : checkTreeNode 11 72 8 [2,3,0,1,0,7,4,0,0,6] [] [] t34887 = true := by
  dsimp only [t34887, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t65951_ok,t65952_ok,t65953_ok,t65954_ok,t65955_ok]
  decide +kernel
def t34886 : CertTree := (.dual 10000 [(741,p 0xaaa520e4c831441882c518828c2),(370,p 0xaaa520e44731439882c518828c2)] [])
theorem t34886_ok : checkTreeNode 11 72 8 [2,3,0,1,7,0,4,0,0,6] [] [] t34886 = true := by
  decide +kernel
def t34885 : CertTree := (.dual 8 [(1,p 0x1554841c79a2948),(1,p 0x1544841c79a2948),(1,p 0x1544841c7962948)] [])
theorem t34885_ok : checkTreeNode 11 72 8 [2,3,7,1,0,0,4,0,0,6] [] [] t34885 = true := by
  decide +kernel
def t34884 : CertTree := (.dual 30 [(1,p 0x1554a41caa2394834518828c2),(2,p 0x1554a41c89e31482c418820c2),(2,p 0x54a42079a29481c318818c2),(1,p 0x29291a294a)] [])
theorem t34884_ok : checkTreeNode 11 72 8 [2,3,0,1,0,0,4,0,0,6] [7] [] t34884 = true := by
  decide +kernel
def t34883 : CertTree := (.branch false t65946 [(2,t65947),(4,t65948),(5,t65949),(7,t65950)])
theorem t34883_ok : checkTreeNode 11 72 8 [2,3,0,1,0,0,4,0,6,7] [] [] t34883 = true := by
  dsimp only [t34883, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t65946_ok,t65947_ok,t65948_ok,t65949_ok,t65950_ok]
  decide +kernel
def t34882 : CertTree := (.dual 9999 [(667,p 0x15294914a40a51c99e39482c518820c2),(666,p 0x15294914a40a51c89e39482c418820c2),(4667,p 0x5294)] [])
theorem t34882_ok : checkTreeNode 11 72 8 [2,3,0,1,0,0,4,7,6,0] [] [] t34882 = true := by
  decide +kernel
def t34881 : CertTree := (.dual 9999 [(667,p 0x1529492a520e25061e39482c518820c2),(666,p 0x1529492a520e21061e39482c418820c2),(4667,p 0x5294)] [])
theorem t34881_ok : checkTreeNode 11 72 8 [2,3,0,1,0,7,4,0,6,0] [] [] t34881 = true := by
  decide +kernel
def t34880 : CertTree := (.dual 8 [(1,p 0x1529492a520e4c731439882c518820c2)] [])
theorem t34880_ok : checkTreeNode 11 72 8 [2,3,0,1,7,0,4,0,6,0] [] [] t34880 = true := by
  decide +kernel
def t34879 : CertTree := (.dual 30 [(1,p 0x1529492a520e5511ca40c51852882942),(2,p 0x54a524a9483913c62902946),(2,p 0xa94a48a42079a2948),(1,p 0x1529491a294a),(9,p 0x5294)] [])
theorem t34879_ok : checkTreeNode 11 72 8 [2,3,7,1,0,0,4,0,6,0] [] [] t34879 = true := by
  decide +kernel
def t34878 : CertTree := (.dual 30 [(1,p 0x2a529254a41caa2394834518828c2),(2,p 0x2a529254a41c89e31482c418820c2),(2,p 0xa94a48a42079a29481c318818c2),(1,p 0x1529491a294a),(9,p 0x5294)] [])
theorem t34878_ok : checkTreeNode 11 72 8 [2,3,0,1,0,0,4,0,6,0] [7] [] t34878 = true := by
  decide +kernel
def t34877 : CertTree := (.branch false t65941 [(2,t65942),(4,t65943),(6,t65944),(7,t65945)])
theorem t34877_ok : checkTreeNode 11 72 8 [2,3,0,1,0,4,0,0,7,6] [] [] t34877 = true := by
  dsimp only [t34877, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t65941_ok,t65942_ok,t65943_ok,t65944_ok,t65945_ok]
  decide +kernel
def t34876 : CertTree := (.branch false t65936 [(2,t65937),(4,t65938),(6,t65939),(8,t65940)])
theorem t34876_ok : checkTreeNode 11 72 8 [2,3,0,1,0,4,0,7,0,6] [] [] t34876 = true := by
  dsimp only [t34876, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t65936_ok,t65937_ok,t65938_ok,t65939_ok,t65940_ok]
  decide +kernel
def t34875 : CertTree := (.branch false t65931 [(2,t65932),(4,t65933),(7,t65934),(8,t65935)])
theorem t34875_ok : checkTreeNode 11 72 8 [2,3,0,1,0,4,7,0,0,6] [] [] t34875 = true := by
  dsimp only [t34875, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t65931_ok,t65932_ok,t65933_ok,t65934_ok,t65935_ok]
  decide +kernel
def t34874 : CertTree := (.dual 10002 [(370,p 0xaaaa92730839441c834618830c2),(618,p 0xaaaa90730739439c82c518828c2),(308,p 0xaa639ce),(679,p 0xaa239ce),(62,p 0x2a4210),(617,p 0x264210),(679,p 0x4a52)] [])
theorem t34874_ok : checkTreeNode 11 72 8 [2,3,0,1,7,4,0,0,0,6] [] [] t34874 = true := by
  decide +kernel
def t34873 : CertTree := (.dual 10001 [(1667,p 0x1555120e61a2948),(1666,p 0x1544f1ce61a2948)] [])
theorem t34873_ok : checkTreeNode 11 72 8 [2,3,7,1,0,4,0,0,0,6] [] [] t34873 = true := by
  decide +kernel
def t34872 : CertTree := (.dual 30 [(1,p 0x1555528e622394834518828c2),(2,p 0x1555520e61e31482c418820c2),(2,p 0x1554f1ce61a29481c318818c2),(1,p 0x14948739c294a)] [])
theorem t34872_ok : checkTreeNode 11 72 8 [2,3,0,1,0,4,0,0,0,6] [7] [] t34872 = true := by
  decide +kernel
def t34871 : CertTree := (.branch false t65926 [(2,t65927),(4,t65928),(6,t65929),(7,t65930)])
theorem t34871_ok : checkTreeNode 11 72 8 [2,3,0,1,0,4,0,0,6,7] [] [] t34871 = true := by
  dsimp only [t34871, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t65926_ok,t65927_ok,t65928_ok,t65929_ok,t65930_ok]
  decide +kernel
def t34870 : CertTree := (.branch false t65921 [(2,t65922),(4,t65923),(6,t65924),(9,t65925)])
theorem t34870_ok : checkTreeNode 11 72 8 [2,3,0,1,0,4,0,7,6,0] [] [] t34870 = true := by
  dsimp only [t34870, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t65921_ok,t65922_ok,t65923_ok,t65924_ok,t65925_ok]
  decide +kernel
def t34869 : CertTree := (.dual 7 [(1,p 0x1529492a4a0e25061e39482c418820c2)] [])
theorem t34869_ok : checkTreeNode 11 72 8 [2,3,0,1,0,4,7,0,6,0] [] [] t34869 = true := by
  decide +kernel
def t34868 : CertTree := (.dual 10002 [(370,p 0x1529492aa92730839441c834618830c2),(618,p 0x1529492aa90730739439c82c518828c2),(308,p 0x1529492639ce),(679,p 0x1529492239ce),(62,p 0x54a5244210),(617,p 0xa5284210),(679,p 0x5294)] [])
theorem t34868_ok : checkTreeNode 11 72 8 [2,3,0,1,7,4,0,0,6,0] [] [] t34868 = true := by
  decide +kernel
def t34867 : CertTree := (.dual 30 [(1,p 0x1529492aa9473111ca40c51852882942),(2,p 0x54a524aaa41cc3c62902946),(2,p 0x2a529254f1ce61a2948),(1,p 0xa94a48739c294a),(9,p 0x5294)] [])
theorem t34867_ok : checkTreeNode 11 72 8 [2,3,7,1,0,4,0,0,6,0] [] [] t34867 = true := by
  decide +kernel
def t34866 : CertTree := (.dual 30 [(1,p 0x2a529255528e622394834518828c2),(2,p 0x2a529255520e61e31482c418820c2),(2,p 0x2a529254f1ce61a29481c318818c2),(1,p 0xa94a48739c294a),(9,p 0x5294)] [])
theorem t34866_ok : checkTreeNode 11 72 8 [2,3,0,1,0,4,0,0,6,0] [7] [] t34866 = true := by
  decide +kernel
def t34865 : CertTree := (.branch false t65916 [(2,t65917),(4,t65918),(6,t65919),(8,t65920)])
theorem t34865_ok : checkTreeNode 11 72 8 [2,3,0,1,0,4,0,6,0,7] [] [] t34865 = true := by
  dsimp only [t34865, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t65916_ok,t65917_ok,t65918_ok,t65919_ok,t65920_ok]
  decide +kernel
def t34864 : CertTree := (.dual 17 [(1,p 0x15294914a41528e622414834618828c2),(1,p 0x15294914a41320e61a314824418820c2)] [])
theorem t34864_ok : checkTreeNode 11 72 8 [2,3,0,1,0,4,0,6,7,0] [] [] t34864 = true := by
  decide +kernel
def t34863 : CertTree := (.dual 9999 [(667,p 0x1554a4a0524e25261e39482c518820c2),(666,p 0xaaa525029271e39482c418820c2),(1334,p 0x2a4a52),(3333,p 0x5294)] [])
theorem t34863_ok : checkTreeNode 11 72 8 [2,3,0,1,0,4,7,6,0,0] [] [] t34863 = true := by
  decide +kernel
def t34862 : CertTree := (.dual 10002 [(370,p 0x1554a4a0a92730839441c834618830c2),(618,p 0x1554a4a0a90730739439c82c518828c2),(308,p 0x155494a039ce),(679,p 0x54a4a439ce),(62,p 0x2a5252),(1296,p 0x2a4a52)] [])
theorem t34862_ok : checkTreeNode 11 72 8 [2,3,0,1,7,4,0,6,0,0] [] [] t34862 = true := by
  decide +kernel
def t34861 : CertTree := (.dual 30 [(1,p 0x1554a4a0a9473111ca40c51852882942),(2,p 0x55529282a41cc3c62902946),(2,p 0x2aa94940f1ce61a2948),(1,p 0xa94948739c294a),(9,p 0x5294)] [])
theorem t34861_ok : checkTreeNode 11 72 8 [2,3,7,1,0,4,0,6,0,0] [] [] t34861 = true := by
  decide +kernel
def t34860 : CertTree := (.dual 30 [(1,p 0x2aa94941528e622394834518828c2),(2,p 0x2aa94941520e61e31482c418820c2),(2,p 0x2aa94940f1ce61a29481c318818c2),(1,p 0xa94948739c294a),(9,p 0x5294)] [])
theorem t34860_ok : checkTreeNode 11 72 8 [2,3,0,1,0,4,0,6,0,0] [7] [] t34860 = true := by
  decide +kernel
def t15540 : CertTree := (.branch false t34884 [(2,t34885),(4,t34886),(5,t34887),(7,t34888),(8,t34889)])
theorem t15540_ok : checkTreeNode 11 72 7 [2,3,0,1,0,0,4,0,0,6] [] [] t15540 = true := by
  dsimp only [t15540, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t34884_ok,t34885_ok,t34886_ok,t34887_ok,t34888_ok,t34889_ok]
  decide +kernel
def t15539 : CertTree := (.branch false t34878 [(2,t34879),(4,t34880),(5,t34881),(7,t34882),(9,t34883)])
theorem t15539_ok : checkTreeNode 11 72 7 [2,3,0,1,0,0,4,0,6,0] [] [] t15539 = true := by
  dsimp only [t15539, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t34878_ok,t34879_ok,t34880_ok,t34881_ok,t34882_ok,t34883_ok]
  decide +kernel
def t15538 : CertTree := (.dual 9999 [(667,p 0x2aa94940a49c99e39482c518820c2),(666,p 0x2aa94940a49c89e39482c418820c2),(1334,p 0x2a4a52),(3333,p 0x5294)] [])
theorem t15538_ok : checkTreeNode 11 72 7 [2,3,0,1,0,0,4,6,0,0] [] [] t15538 = true := by
  decide +kernel
def t15537 : CertTree := (.dual 20 [(1,p 0x2aaaa520e25061e39482c418820c2),(1,p 0x2aaaa4a0e21061e39482c418820c2),(1,p 0x2aaaa4a0e21061e394824418820c2),(3,p 0x2a4a52)] [])
theorem t15537_ok : checkTreeNode 11 72 7 [2,3,0,1,0,6,4,0,0,0] [] [] t15537 = true := by
  decide +kernel
def t15536 : CertTree := (.dual 10001 [(556,p 0x2aaaa520e4c931441882c518828c2),(555,p 0x2aaaa520e44731439882c518828c2),(2222,p 0x2a4a52)] [])
theorem t15536_ok : checkTreeNode 11 72 7 [2,3,0,1,6,0,4,0,0,0] [] [] t15536 = true := by
  decide +kernel
def t15535 : CertTree := (.dual 30 [(1,p 0x2aaaa520e5511ca40c51852882942),(2,p 0xaaaa9483913c62902946),(2,p 0x1554a42079a2948),(1,p 0x1529291a294a),(9,p 0x5294)] [])
theorem t15535_ok : checkTreeNode 11 72 7 [2,3,6,1,0,0,4,0,0,0] [] [] t15535 = true := by
  decide +kernel
def t15534 : CertTree := (.dual 30 [(1,p 0x55554a41caa2394834518828c2),(2,p 0x55554a41c89e31482c418820c2),(2,p 0x1554a42079a29481c318818c2),(1,p 0x1529291a294a),(9,p 0x5294)] [])
theorem t15534_ok : checkTreeNode 11 72 7 [2,3,0,1,0,0,4,0,0,0] [6] [] t15534 = true := by
  decide +kernel
def t15533 : CertTree := (.branch false t34872 [(2,t34873),(4,t34874),(6,t34875),(7,t34876),(8,t34877)])
theorem t15533_ok : checkTreeNode 11 72 7 [2,3,0,1,0,4,0,0,0,6] [] [] t15533 = true := by
  dsimp only [t15533, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t34872_ok,t34873_ok,t34874_ok,t34875_ok,t34876_ok,t34877_ok]
  decide +kernel
def t15532 : CertTree := (.branch false t34866 [(2,t34867),(4,t34868),(6,t34869),(7,t34870),(9,t34871)])
theorem t15532_ok : checkTreeNode 11 72 7 [2,3,0,1,0,4,0,0,6,0] [] [] t15532 = true := by
  dsimp only [t15532, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t34866_ok,t34867_ok,t34868_ok,t34869_ok,t34870_ok,t34871_ok]
  decide +kernel
def t15531 : CertTree := (.branch false t34860 [(2,t34861),(4,t34862),(6,t34863),(8,t34864),(9,t34865)])
theorem t15531_ok : checkTreeNode 11 72 7 [2,3,0,1,0,4,0,6,0,0] [] [] t15531 = true := by
  dsimp only [t15531, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t34860_ok,t34861_ok,t34862_ok,t34863_ok,t34864_ok,t34865_ok]
  decide +kernel
def t15530 : CertTree := (.dual 20 [(1,p 0x2aaaa520e25061e39482c418820c2),(1,p 0x2aaaa4a0e21061e39482c418820c2),(1,p 0x2aaaa4a0e21061e394824418820c2),(3,p 0x2a4a52)] [])
theorem t15530_ok : checkTreeNode 11 72 7 [2,3,0,1,0,4,6,0,0,0] [] [] t15530 = true := by
  decide +kernel
def t15529 : CertTree := (.dual 10002 [(370,p 0x2aaaaa92730839441c834618830c2),(618,p 0x2aaaaa90730739439c82c518828c2),(308,p 0x2aaa639ce),(679,p 0x2aaa239ce),(62,p 0xaaa4210),(617,p 0xaa64210),(679,p 0x2a4a52)] [])
theorem t15529_ok : checkTreeNode 11 72 7 [2,3,0,1,6,4,0,0,0,0] [] [] t15529 = true := by
  decide +kernel
def t15528 : CertTree := (.dual 30 [(1,p 0x2aaaaa9473111ca40c51852882942),(2,p 0xaaaaaa41cc3c62902946),(2,p 0x55554f1ce61a2948),(1,p 0xa94948739c294a),(9,p 0x5294)] [])
theorem t15528_ok : checkTreeNode 11 72 7 [2,3,6,1,0,4,0,0,0,0] [] [] t15528 = true := by
  decide +kernel
def t15527 : CertTree := (.dual 30 [(1,p 0x55555528e622394834518828c2),(2,p 0x55555520e61e31482c418820c2),(2,p 0x55554f1ce61a29481c318818c2),(1,p 0xa94948739c294a),(9,p 0x5294)] [])
theorem t15527_ok : checkTreeNode 11 72 7 [2,3,0,1,0,4,0,0,0,0] [6] [] t15527 = true := by
  decide +kernel
def t5308 : CertTree := (.branch false t15534 [(2,t15535),(4,t15536),(5,t15537),(7,t15538),(8,t15539),(9,t15540)])
theorem t5308_ok : checkTreeNode 11 72 6 [2,3,0,1,0,0,4,0,0,0] [] [] t5308 = true := by
  dsimp only [t5308, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t15534_ok,t15535_ok,t15536_ok,t15537_ok,t15538_ok,t15539_ok,t15540_ok]
  decide +kernel
def t5307 : CertTree := (.branch false t15527 [(2,t15528),(4,t15529),(6,t15530),(7,t15531),(8,t15532),(9,t15533)])
theorem t5307_ok : checkTreeNode 11 72 6 [2,3,0,1,0,4,0,0,0,0] [] [] t5307 = true := by
  dsimp only [t5307, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t15527_ok,t15528_ok,t15529_ok,t15530_ok,t15531_ok,t15532_ok,t15533_ok]
  decide +kernel
def t1413 : CertTree := (.advance 0 2 t5308)
theorem t1413_ok : checkTreeNode 11 72 5 [2,3,0,1,0,0,4,0,0,0] [] [] t1413 = true := by
  dsimp only [t1413, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t5308_ok]
  decide +kernel
def t1412 : CertTree := (.advance 0 2 t5307)
theorem t1412_ok : checkTreeNode 11 72 5 [2,3,0,1,0,4,0,0,0,0] [] [] t1412 = true := by
  dsimp only [t1412, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t5307_ok]
  decide +kernel
end Pure11L72
