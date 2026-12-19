import Pure12L85C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000

namespace Pure12L85
open LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge
open LeapsInBounds.Golomb
def t209993 : CertTree := (.conflictDup 4 6 7 9)
theorem t209993_ok : checkTreeNode 12 85 16 [4,1,0,8,10,7,6,15,2,9,3] [] [] t209993 = true := by
  decide +kernel
def t209992 : CertTree := (.conflictDup 2 4 4 7)
theorem t209992_ok : checkTreeNode 12 85 16 [4,1,15,8,10,7,6,0,2,9,3] [] [] t209992 = true := by
  decide +kernel
def t209991 : CertTree := (.dual 48 [(2,p 0xb968389418420a34518828c2),(1,p 0x5c941c420c2c418820c2),(2,p 0x5c841c420c24418820c2),(3,p 0x22420e1c318818c2),(1,p 0x4210)] [])
theorem t209991_ok : checkTreeNode 12 85 16 [4,1,0,8,10,7,6,0,2,9,3] [15] [] t209991 = true := by
  decide +kernel
def t207185 : CertTree := (.branch false t209991 [(2,t209992),(7,t209993)])
theorem t207185_ok : checkTreeNode 12 85 15 [4,1,0,8,10,7,6,0,2,9,3] [] [] t207185 = true := by
  dsimp only [t207185, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t209991_ok,t209992_ok,t209993_ok]
  decide +kernel
def t207184 : CertTree := (.conflictDup 3 5 7 9)
theorem t207184_ok : checkTreeNode 12 85 15 [4,1,0,9,7,12,6,14,2,8,3] [] [] t207184 = true := by
  decide +kernel
def t207183 : CertTree := (.conflictDup 0 3 4 6)
theorem t207183_ok : checkTreeNode 12 85 15 [4,1,14,9,7,12,6,0,2,8,3] [] [] t207183 = true := by
  decide +kernel
def t207182 : CertTree := (.dual 48 [(2,p 0xb968389418420a34518828c2),(1,p 0x5c941c420c2c418820c2),(2,p 0x5c841c420c24418820c2),(3,p 0x22420e1c318818c2),(1,p 0x4210)] [])
theorem t207182_ok : checkTreeNode 12 85 15 [4,1,0,9,7,12,6,0,2,8,3] [14] [] t207182 = true := by
  decide +kernel
def t207181 : CertTree := (.conflictDup 4 7 7 11)
theorem t207181_ok : checkTreeNode 12 85 15 [4,1,0,7,12,9,6,14,2,8,3] [] [] t207181 = true := by
  decide +kernel
def t207180 : CertTree := (.conflictDup 1 3 5 7)
theorem t207180_ok : checkTreeNode 12 85 15 [4,1,14,7,12,9,6,0,2,8,3] [] [] t207180 = true := by
  decide +kernel
def t207179 : CertTree := (.dual 48 [(2,p 0xb968389418420a34518828c2),(1,p 0x5c941c420c2c418820c2),(2,p 0x5c841c420c24418820c2),(3,p 0x22420e1c318818c2),(1,p 0x4210)] [])
theorem t207179_ok : checkTreeNode 12 85 15 [4,1,0,7,12,9,6,0,2,8,3] [14] [] t207179 = true := by
  decide +kernel
def t199199 : CertTree := (.advance 8 11 t207185)
theorem t199199_ok : checkTreeNode 12 85 14 [4,1,0,8,10,7,6,0,2,9,3] [] [] t199199 = true := by
  dsimp only [t199199, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t207185_ok]
  decide +kernel
def t199198 : CertTree := (.branch false t207182 [(2,t207183),(7,t207184)])
theorem t199198_ok : checkTreeNode 12 85 14 [4,1,0,9,7,12,6,0,2,8,3] [] [] t199198 = true := by
  dsimp only [t199198, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t207182_ok,t207183_ok,t207184_ok]
  decide +kernel
def t199197 : CertTree := (.conflictDup 3 5 7 9)
theorem t199197_ok : checkTreeNode 12 85 14 [4,1,0,8,7,10,6,13,2,9,3] [] [] t199197 = true := by
  decide +kernel
def t199196 : CertTree := (.conflictDup 1 3 8 11)
theorem t199196_ok : checkTreeNode 12 85 14 [4,1,13,8,7,10,6,0,2,9,3] [] [] t199196 = true := by
  decide +kernel
def t199195 : CertTree := (.dual 48 [(2,p 0xb968389418420a34518828c2),(1,p 0x5c941c420c2c418820c2),(2,p 0x5c841c420c24418820c2),(3,p 0x22420e1c318818c2),(1,p 0x4210)] [])
theorem t199195_ok : checkTreeNode 12 85 14 [4,1,0,8,7,10,6,0,2,9,3] [13] [] t199195 = true := by
  decide +kernel
def t199194 : CertTree := (.branch false t207179 [(2,t207180),(7,t207181)])
theorem t199194_ok : checkTreeNode 12 85 14 [4,1,0,7,12,9,6,0,2,8,3] [] [] t199194 = true := by
  dsimp only [t199194, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t207179_ok,t207180_ok,t207181_ok]
  decide +kernel
def t199193 : CertTree := (.conflictDup 4 7 7 10)
theorem t199193_ok : checkTreeNode 12 85 14 [4,1,0,7,8,10,6,13,2,9,3] [] [] t199193 = true := by
  decide +kernel
def t199192 : CertTree := (.conflictDup 1 3 8 11)
theorem t199192_ok : checkTreeNode 12 85 14 [4,1,13,7,8,10,6,0,2,9,3] [] [] t199192 = true := by
  decide +kernel
def t199191 : CertTree := (.dual 48 [(2,p 0xb968389418420a34518828c2),(1,p 0x5c941c420c2c418820c2),(2,p 0x5c841c420c24418820c2),(3,p 0x22420e1c318818c2),(1,p 0x4210)] [])
theorem t199191_ok : checkTreeNode 12 85 14 [4,1,0,7,8,10,6,0,2,9,3] [13] [] t199191 = true := by
  decide +kernel
def t181276 : CertTree := (.advance 5 7 t199199)
theorem t181276_ok : checkTreeNode 12 85 13 [4,1,0,8,10,7,6,0,2,9,3] [] [] t181276 = true := by
  dsimp only [t181276, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t199199_ok]
  decide +kernel
def t181275 : CertTree := (.dual 48 [(2,p 0x4c8314398834518828c2),(1,p 0x44731431882c418820c2),(2,p 0x447314318824418820c2),(3,p 0x1e318a1c318818c2),(1,p 0x318c)] [])
theorem t181275_ok : checkTreeNode 12 85 13 [4,1,0,9,7,0,6,12,2,8,3] [] [] t181275 = true := by
  decide +kernel
def t181274 : CertTree := (.advance 8 11 t199198)
theorem t181274_ok : checkTreeNode 12 85 13 [4,1,0,9,7,12,6,0,2,8,3] [] [] t181274 = true := by
  dsimp only [t181274, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t199198_ok]
  decide +kernel
def t181273 : CertTree := (.conflictDup 1 3 8 11)
theorem t181273_ok : checkTreeNode 12 85 13 [4,1,12,9,7,0,6,0,2,8,3] [] [] t181273 = true := by
  decide +kernel
def t181272 : CertTree := (.dual 48 [(2,p 0x2e5a0e4c8314398834518828c2),(1,p 0x2e4a0e44731431882c418820c2),(2,p 0x2e420e447314318824418820c2),(3,p 0x1121071e318a1c318818c2),(1,p 0x8420318c)] [])
theorem t181272_ok : checkTreeNode 12 85 13 [4,1,0,9,7,0,6,0,2,8,3] [12] [] t181272 = true := by
  decide +kernel
def t181271 : CertTree := (.branch false t199195 [(2,t199196),(7,t199197)])
theorem t181271_ok : checkTreeNode 12 85 13 [4,1,0,8,7,10,6,0,2,9,3] [] [] t181271 = true := by
  dsimp only [t181271, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t199195_ok,t199196_ok,t199197_ok]
  decide +kernel
def t181270 : CertTree := (.dual 48 [(2,p 0x22394834518828c2),(1,p 0x1e31482c418820c2),(2,p 0x1e314824418820c2),(3,p 0x1a29481c318818c2),(1,p 0x294a)] [])
theorem t181270_ok : checkTreeNode 12 85 13 [4,1,0,7,0,9,6,12,2,8,3] [] [] t181270 = true := by
  decide +kernel
def t181269 : CertTree := (.advance 8 11 t199194)
theorem t181269_ok : checkTreeNode 12 85 13 [4,1,0,7,12,9,6,0,2,8,3] [] [] t181269 = true := by
  dsimp only [t181269, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t199194_ok]
  decide +kernel
def t181268 : CertTree := (.conflictDup 1 3 8 11)
theorem t181268_ok : checkTreeNode 12 85 13 [4,1,12,7,0,9,6,0,2,8,3] [] [] t181268 = true := by
  decide +kernel
def t181267 : CertTree := (.dual 48 [(2,p 0x2e5a0e250622394834518828c2),(1,p 0x2e4a0e21061e31482c418820c2),(2,p 0x2e420e21061e314824418820c2),(3,p 0x1121071a29481c318818c2),(1,p 0x8420294a)] [])
theorem t181267_ok : checkTreeNode 12 85 13 [4,1,0,7,0,9,6,0,2,8,3] [12] [] t181267 = true := by
  decide +kernel
def t181266 : CertTree := (.branch false t199191 [(2,t199192),(7,t199193)])
theorem t181266_ok : checkTreeNode 12 85 13 [4,1,0,7,8,10,6,0,2,9,3] [] [] t181266 = true := by
  dsimp only [t181266, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t199191_ok,t199192_ok,t199193_ok]
  decide +kernel
def t150336 : CertTree := (.advance 9 11 t181276)
theorem t150336_ok : checkTreeNode 12 85 12 [4,1,0,8,10,7,6,0,2,9,3] [] [] t150336 = true := by
  dsimp only [t150336, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t181276_ok]
  decide +kernel
def t150335 : CertTree := (.branch false t181272 [(2,t181273),(5,t181274),(7,t181275)])
theorem t150335_ok : checkTreeNode 12 85 12 [4,1,0,9,7,0,6,0,2,8,3] [] [] t150335 = true := by
  dsimp only [t150335, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t181272_ok,t181273_ok,t181274_ok,t181275_ok]
  decide +kernel
def t150334 : CertTree := (.advance 9 11 t181271)
theorem t150334_ok : checkTreeNode 12 85 12 [4,1,0,8,7,10,6,0,2,9,3] [] [] t150334 = true := by
  dsimp only [t150334, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t181271_ok]
  decide +kernel
def t150333 : CertTree := (.branch false t181267 [(2,t181268),(4,t181269),(7,t181270)])
theorem t150333_ok : checkTreeNode 12 85 12 [4,1,0,7,0,9,6,0,2,8,3] [] [] t150333 = true := by
  dsimp only [t150333, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t181267_ok,t181268_ok,t181269_ok,t181270_ok]
  decide +kernel
def t150332 : CertTree := (.conflictDup 7 9 9 11)
theorem t150332_ok : checkTreeNode 12 85 12 [4,1,0,7,9,8,6,11,2,10,3] [] [] t150332 = true := by
  decide +kernel
def t150331 : CertTree := (.conflictDup 1 3 8 10)
theorem t150331_ok : checkTreeNode 12 85 12 [4,1,11,7,9,8,6,0,2,10,3] [] [] t150331 = true := by
  decide +kernel
def t150330 : CertTree := (.dual 48 [(2,p 0xb968389418420a34518828c2),(1,p 0x5c941c420c2c418820c2),(2,p 0x5c841c420c24418820c2),(3,p 0x22420e1c318818c2),(1,p 0x4210)] [])
theorem t150330_ok : checkTreeNode 12 85 12 [4,1,0,7,9,8,6,0,2,10,3] [11] [] t150330 = true := by
  decide +kernel
def t150329 : CertTree := (.advance 9 11 t181266)
theorem t150329_ok : checkTreeNode 12 85 12 [4,1,0,7,8,10,6,0,2,9,3] [] [] t150329 = true := by
  dsimp only [t150329, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t181266_ok]
  decide +kernel
def t110928 : CertTree := (.conflictDup 5 7 9 11)
theorem t110928_ok : checkTreeNode 12 85 11 [4,1,0,9,8,7,6,0,2,10,3] [] [] t110928 = true := by
  decide +kernel
def t110927 : CertTree := (.dual 48 [(2,p 0xb96a48b5205a8e34518828c2),(1,p 0x5cb5245a902c418820c2),(2,p 0x5cb5245a9024418820c2),(3,p 0x2e5a921c318818c2),(1,p 0x5a94)] [])
theorem t110927_ok : checkTreeNode 12 85 11 [4,1,0,9,8,7,6,10,2,0,3] [] [] t110927 = true := by
  decide +kernel
def t110926 : CertTree := (.conflictDup 0 3 4 6)
theorem t110926_ok : checkTreeNode 12 85 11 [4,1,10,9,8,7,6,0,2,0,3] [] [] t110926 = true := by
  decide +kernel
def t110925 : CertTree := (.dual 48 [(2,p 0x5cb524b968389418420a34518828c2),(1,p 0x2e5a925c941c420c2c418820c2),(2,p 0x2e5a925c841c420c24418820c2),(3,p 0x172d4922420e1c318818c2),(1,p 0xb5284210)] [])
theorem t110925_ok : checkTreeNode 12 85 11 [4,1,0,9,8,7,6,0,2,0,3] [10] [] t110925 = true := by
  decide +kernel
def t110924 : CertTree := (.conflictDup 7 9 9 11)
theorem t110924_ok : checkTreeNode 12 85 11 [4,1,0,8,0,7,6,10,2,9,3] [] [] t110924 = true := by
  decide +kernel
def t110923 : CertTree := (.advance 8 10 t150336)
theorem t110923_ok : checkTreeNode 12 85 11 [4,1,0,8,10,7,6,0,2,9,3] [] [] t110923 = true := by
  dsimp only [t110923, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t150336_ok]
  decide +kernel
def t110922 : CertTree := (.conflictDup 1 3 8 10)
theorem t110922_ok : checkTreeNode 12 85 11 [4,1,10,8,0,7,6,0,2,9,3] [] [] t110922 = true := by
  decide +kernel
def t110921 : CertTree := (.dual 48 [(2,p 0x2e5a0e250622394834518828c2),(1,p 0x2e4a0e21061e31482c418820c2),(2,p 0x2e420e21061e314824418820c2),(3,p 0x1121071a29481c318818c2),(1,p 0x8420294a)] [])
theorem t110921_ok : checkTreeNode 12 85 11 [4,1,0,8,0,7,6,0,2,9,3] [10] [] t110921 = true := by
  decide +kernel
def t110920 : CertTree := (.conflictDup 5 7 9 11)
theorem t110920_ok : checkTreeNode 12 85 11 [4,1,0,8,9,7,6,0,2,10,3] [] [] t110920 = true := by
  decide +kernel
def t110919 : CertTree := (.conflictDup 4 6 6 8)
theorem t110919_ok : checkTreeNode 12 85 11 [4,1,0,8,9,7,6,10,2,0,3] [] [] t110919 = true := by
  decide +kernel
def t110918 : CertTree := (.dual 48 [(2,p 0x5cb524b968389418420a),(1,p 0x2e5a925c941c420c),(2,p 0x2e5a925c841c420c),(3,p 0x172d4922420e),(1,p 0xb5284210)] [])
theorem t110918_ok : checkTreeNode 12 85 11 [4,1,10,8,9,7,6,0,2,0,3] [] [] t110918 = true := by
  decide +kernel
def t110917 : CertTree := (.dual 48 [(2,p 0x5cb524b968389418420a34518828c2),(1,p 0x2e5a925c941c420c2c418820c2),(2,p 0x2e5a925c841c420c24418820c2),(3,p 0x172d4922420e1c318818c2),(1,p 0xb5284210)] [])
theorem t110917_ok : checkTreeNode 12 85 11 [4,1,0,8,9,7,6,0,2,0,3] [10] [] t110917 = true := by
  decide +kernel
def t110916 : CertTree := (.advance 9 11 t150335)
theorem t110916_ok : checkTreeNode 12 85 11 [4,1,0,9,7,0,6,0,2,8,3] [] [] t110916 = true := by
  dsimp only [t110916, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t150335_ok]
  decide +kernel
def t110915 : CertTree := (.conflictDup 4 6 8 11)
theorem t110915_ok : checkTreeNode 12 85 11 [4,1,0,9,7,8,6,0,2,10,3] [] [] t110915 = true := by
  decide +kernel
def t110914 : CertTree := (.conflictDup 3 5 6 8)
theorem t110914_ok : checkTreeNode 12 85 11 [4,1,0,9,7,8,6,10,2,0,3] [] [] t110914 = true := by
  decide +kernel
def t110913 : CertTree := (.conflictDup 0 3 4 6)
theorem t110913_ok : checkTreeNode 12 85 11 [4,1,10,9,7,8,6,0,2,0,3] [] [] t110913 = true := by
  decide +kernel
def t110912 : CertTree := (.dual 48 [(2,p 0x5cb524b968389418420a34518828c2),(1,p 0x2e5a925c941c420c2c418820c2),(2,p 0x2e5a925c841c420c24418820c2),(3,p 0x172d4922420e1c318818c2),(1,p 0xb5284210)] [])
theorem t110912_ok : checkTreeNode 12 85 11 [4,1,0,9,7,8,6,0,2,0,3] [10] [] t110912 = true := by
  decide +kernel
def t110911 : CertTree := (.conflictDup 7 9 9 11)
theorem t110911_ok : checkTreeNode 12 85 11 [4,1,0,8,7,0,6,10,2,9,3] [] [] t110911 = true := by
  decide +kernel
def t110910 : CertTree := (.advance 8 10 t150334)
theorem t110910_ok : checkTreeNode 12 85 11 [4,1,0,8,7,10,6,0,2,9,3] [] [] t110910 = true := by
  dsimp only [t110910, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t150334_ok]
  decide +kernel
def t110909 : CertTree := (.conflictDup 1 3 8 10)
theorem t110909_ok : checkTreeNode 12 85 11 [4,1,10,8,7,0,6,0,2,9,3] [] [] t110909 = true := by
  decide +kernel
def t110908 : CertTree := (.dual 48 [(2,p 0x2e5a0e4c8314398834518828c2),(1,p 0x2e4a0e44731431882c418820c2),(2,p 0x2e420e447314318824418820c2),(3,p 0x1121071e318a1c318818c2),(1,p 0x8420318c)] [])
theorem t110908_ok : checkTreeNode 12 85 11 [4,1,0,8,7,0,6,0,2,9,3] [10] [] t110908 = true := by
  decide +kernel
def t110907 : CertTree := (.advance 9 11 t150333)
theorem t110907_ok : checkTreeNode 12 85 11 [4,1,0,7,0,9,6,0,2,8,3] [] [] t110907 = true := by
  dsimp only [t110907, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t150333_ok]
  decide +kernel
def t110906 : CertTree := (.branch false t150330 [(2,t150331),(7,t150332)])
theorem t110906_ok : checkTreeNode 12 85 11 [4,1,0,7,9,8,6,0,2,10,3] [] [] t110906 = true := by
  dsimp only [t110906, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t150330_ok,t150331_ok,t150332_ok]
  decide +kernel
def t110905 : CertTree := (.conflictDup 3 5 6 8)
theorem t110905_ok : checkTreeNode 12 85 11 [4,1,0,7,9,8,6,10,2,0,3] [] [] t110905 = true := by
  decide +kernel
def t110904 : CertTree := (.conflictDup 2 4 4 6)
theorem t110904_ok : checkTreeNode 12 85 11 [4,1,10,7,9,8,6,0,2,0,3] [] [] t110904 = true := by
  decide +kernel
def t110903 : CertTree := (.dual 48 [(2,p 0x5cb524b968389418420a34518828c2),(1,p 0x2e5a925c941c420c2c418820c2),(2,p 0x2e5a925c841c420c24418820c2),(3,p 0x172d4922420e1c318818c2),(1,p 0xb5284210)] [])
theorem t110903_ok : checkTreeNode 12 85 11 [4,1,0,7,9,8,6,0,2,0,3] [10] [] t110903 = true := by
  decide +kernel
def t110902 : CertTree := (.conflictDup 7 9 9 11)
theorem t110902_ok : checkTreeNode 12 85 11 [4,1,0,7,8,0,6,10,2,9,3] [] [] t110902 = true := by
  decide +kernel
def t110901 : CertTree := (.advance 8 10 t150329)
theorem t110901_ok : checkTreeNode 12 85 11 [4,1,0,7,8,10,6,0,2,9,3] [] [] t110901 = true := by
  dsimp only [t110901, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t150329_ok]
  decide +kernel
def t110900 : CertTree := (.conflictDup 1 3 8 10)
theorem t110900_ok : checkTreeNode 12 85 11 [4,1,10,7,8,0,6,0,2,9,3] [] [] t110900 = true := by
  decide +kernel
def t110899 : CertTree := (.dual 48 [(2,p 0x2e5a0e4c8314398834518828c2),(1,p 0x2e4a0e44731431882c418820c2),(2,p 0x2e420e447314318824418820c2),(3,p 0x1121071e318a1c318818c2),(1,p 0x8420318c)] [])
theorem t110899_ok : checkTreeNode 12 85 11 [4,1,0,7,8,0,6,0,2,9,3] [10] [] t110899 = true := by
  decide +kernel
def t72908 : CertTree := (.dual 2 [(1,p 0x942058e18c4)] [])
theorem t72908_ok : checkTreeNode 12 85 10 [4,1,0,0,8,7,6,0,2,9,3] [] [] t72908 = true := by
  decide +kernel
def t72907 : CertTree := (.conflictDup 4 6 6 8)
theorem t72907_ok : checkTreeNode 12 85 10 [4,1,0,0,8,7,6,9,2,0,3] [] [] t72907 = true := by
  decide +kernel
def t72906 : CertTree := (.branch false t110925 [(2,t110926),(7,t110927),(9,t110928)])
theorem t72906_ok : checkTreeNode 12 85 10 [4,1,0,9,8,7,6,0,2,0,3] [] [] t72906 = true := by
  dsimp only [t72906, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t110925_ok,t110926_ok,t110927_ok,t110928_ok]
  decide +kernel
def t72905 : CertTree := (.dual 11 [(2,p 0x5cb524992838841858841842082102),(1,p 0xb94a4884202108)] [])
theorem t72905_ok : checkTreeNode 12 85 10 [4,1,9,0,8,7,6,0,2,0,3] [] [] t72905 = true := by
  decide +kernel
def t72904 : CertTree := (.dual 48 [(2,p 0x172d492e5a0e250610828f34518828c2),(1,p 0xb96a497250710830d2c418820c2),(2,p 0xb96a497210710830d24418820c2),(3,p 0x5cb524890838b1c318818c2),(1,p 0x16a5084202108)] [])
theorem t72904_ok : checkTreeNode 12 85 10 [4,1,0,0,8,7,6,0,2,0,3] [9] [] t72904 = true := by
  decide +kernel
def t72903 : CertTree := (.branch false t110921 [(2,t110922),(4,t110923),(7,t110924)])
theorem t72903_ok : checkTreeNode 12 85 10 [4,1,0,8,0,7,6,0,2,9,3] [] [] t72903 = true := by
  dsimp only [t72903, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t110921_ok,t110922_ok,t110923_ok,t110924_ok]
  decide +kernel
def t72902 : CertTree := (.dual 48 [(2,p 0x5cb5245a902d4722394834518828c2),(1,p 0x2e5a922d481e31482c418820c2),(2,p 0x2e5a922d481e314824418820c2),(3,p 0x172d491a29481c318818c2),(1,p 0xb528294a)] [])
theorem t72902_ok : checkTreeNode 12 85 10 [4,1,0,8,0,7,6,9,2,0,3] [] [] t72902 = true := by
  decide +kernel
def t72901 : CertTree := (.branch false t110917 [(2,t110918),(7,t110919),(9,t110920)])
theorem t72901_ok : checkTreeNode 12 85 10 [4,1,0,8,9,7,6,0,2,0,3] [] [] t72901 = true := by
  dsimp only [t72901, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t110917_ok,t110918_ok,t110919_ok,t110920_ok]
  decide +kernel
def t72900 : CertTree := (.dual 9998 [(333,p 0x2e5a925c941c4a0c3c72903146),(667,p 0x172d49264a0e21061a3148),(667,p 0xb96a49321071a3148),(666,p 0xb96a49321071a2948)] [])
theorem t72900_ok : checkTreeNode 12 85 10 [4,1,9,8,0,7,6,0,2,0,3] [] [] t72900 = true := by
  decide +kernel
def t72899 : CertTree := (.dual 48 [(2,p 0x172d492e5a0e250622394834518828c2),(1,p 0x172d492e4a0e21061e31482c418820c2),(2,p 0x172d492e420e21061e314824418820c2),(3,p 0xb96a49121071a29481c318818c2),(1,p 0x16a508420294a)] [])
theorem t72899_ok : checkTreeNode 12 85 10 [4,1,0,8,0,7,6,0,2,0,3] [9] [] t72899 = true := by
  decide +kernel
def t72898 : CertTree := (.conflictDup 7 9 9 11)
theorem t72898_ok : checkTreeNode 12 85 10 [4,1,0,0,7,0,6,9,2,8,3] [] [] t72898 = true := by
  decide +kernel
def t72897 : CertTree := (.dual 10000 [(1111,p 0xa92838b1c318818c2),(2222,p 0x12840b1c318818c2),(3334,p 0x2108)] [])
theorem t72897_ok : checkTreeNode 12 85 10 [4,1,0,0,7,9,6,0,2,8,3] [] [] t72897 = true := by
  decide +kernel
def t72896 : CertTree := (.advance 8 10 t110916)
theorem t72896_ok : checkTreeNode 12 85 10 [4,1,0,9,7,0,6,0,2,8,3] [] [] t72896 = true := by
  dsimp only [t72896, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t110916_ok]
  decide +kernel
def t72895 : CertTree := (.conflictDup 1 3 8 10)
theorem t72895_ok : checkTreeNode 12 85 10 [4,1,9,0,7,0,6,0,2,8,3] [] [] t72895 = true := by
  decide +kernel
def t72894 : CertTree := (.dual 48 [(2,p 0x5cb41c990628f34518828c2),(1,p 0x5c941c88e628d2c418820c2),(2,p 0x5c841c88e628d24418820c2),(3,p 0x44841c78c628b1c318818c2),(1,p 0x1084063182108)] [])
theorem t72894_ok : checkTreeNode 12 85 10 [4,1,0,0,7,0,6,0,2,8,3] [9] [] t72894 = true := by
  decide +kernel
def t72893 : CertTree := (.conflictDup 5 7 8 11)
theorem t72893_ok : checkTreeNode 12 85 10 [4,1,0,0,7,8,6,0,2,9,3] [] [] t72893 = true := by
  decide +kernel
def t72892 : CertTree := (.conflictDup 4 6 6 8)
theorem t72892_ok : checkTreeNode 12 85 10 [4,1,0,0,7,8,6,9,2,0,3] [] [] t72892 = true := by
  decide +kernel
def t72891 : CertTree := (.branch false t110912 [(2,t110913),(7,t110914),(9,t110915)])
theorem t72891_ok : checkTreeNode 12 85 10 [4,1,0,9,7,8,6,0,2,0,3] [] [] t72891 = true := by
  dsimp only [t72891, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t110912_ok,t110913_ok,t110914_ok,t110915_ok]
  decide +kernel
def t72890 : CertTree := (.conflictDup 0 3 5 7)
theorem t72890_ok : checkTreeNode 12 85 10 [4,1,9,0,7,8,6,0,2,0,3] [] [] t72890 = true := by
  decide +kernel
def t72889 : CertTree := (.dual 48 [(2,p 0x172d492e5a0e250610828f34518828c2),(1,p 0xb96a497250710830d2c418820c2),(2,p 0xb96a497210710830d24418820c2),(3,p 0x5cb524890838b1c318818c2),(1,p 0x16a5084202108)] [])
theorem t72889_ok : checkTreeNode 12 85 10 [4,1,0,0,7,8,6,0,2,0,3] [9] [] t72889 = true := by
  decide +kernel
def t72888 : CertTree := (.branch false t110908 [(2,t110909),(5,t110910),(7,t110911)])
theorem t72888_ok : checkTreeNode 12 85 10 [4,1,0,8,7,0,6,0,2,9,3] [] [] t72888 = true := by
  dsimp only [t72888, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t110908_ok,t110909_ok,t110910_ok,t110911_ok]
  decide +kernel
def t72887 : CertTree := (.conflictDup 3 5 6 8)
theorem t72887_ok : checkTreeNode 12 85 10 [4,1,0,8,7,0,6,9,2,0,3] [] [] t72887 = true := by
  decide +kernel
def t72886 : CertTree := (.conflictDup 3 5 5 7)
theorem t72886_ok : checkTreeNode 12 85 10 [4,1,0,8,7,9,6,0,2,0,3] [] [] t72886 = true := by
  decide +kernel
def t72885 : CertTree := (.dual 48 [(2,p 0x2e5a925cb41c99062873103186),(1,p 0x172d492e4a0e4473143188),(2,p 0x172d492e420e4473143188),(3,p 0xb96a49121071e318a),(1,p 0x16a508420318c)] [])
theorem t72885_ok : checkTreeNode 12 85 10 [4,1,9,8,7,0,6,0,2,0,3] [] [] t72885 = true := by
  decide +kernel
def t72884 : CertTree := (.dual 48 [(2,p 0x172d492e5a0e4c8314398834518828c2),(1,p 0x172d492e4a0e44731431882c418820c2),(2,p 0x172d492e420e447314318824418820c2),(3,p 0xb96a49121071e318a1c318818c2),(1,p 0x16a508420318c)] [])
theorem t72884_ok : checkTreeNode 12 85 10 [4,1,0,8,7,0,6,0,2,0,3] [9] [] t72884 = true := by
  decide +kernel
def t72883 : CertTree := (.conflictDup 7 9 9 11)
theorem t72883_ok : checkTreeNode 12 85 10 [4,1,0,7,0,0,6,9,2,8,3] [] [] t72883 = true := by
  decide +kernel
def t72882 : CertTree := (.advance 8 10 t110907)
theorem t72882_ok : checkTreeNode 12 85 10 [4,1,0,7,0,9,6,0,2,8,3] [] [] t72882 = true := by
  dsimp only [t72882, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t110907_ok]
  decide +kernel
def t72881 : CertTree := (.dual 10000 [(667,p 0x2e5a0e4c731439882c518828c2),(666,p 0x2a4a0e3c7314318824418820c2),(1334,p 0x318c)] [])
theorem t72881_ok : checkTreeNode 12 85 10 [4,1,0,7,9,0,6,0,2,8,3] [] [] t72881 = true := by
  decide +kernel
def t72880 : CertTree := (.conflictDup 1 3 8 10)
theorem t72880_ok : checkTreeNode 12 85 10 [4,1,9,7,0,0,6,0,2,8,3] [] [] t72880 = true := by
  decide +kernel
def t72879 : CertTree := (.dual 48 [(2,p 0x5cb41c9a2394834518828c2),(1,p 0x5c941c89e31482c418820c2),(2,p 0x5c841c89e314824418820c2),(3,p 0x44841c79a29481c318818c2),(1,p 0x21081a294a)] [])
theorem t72879_ok : checkTreeNode 12 85 10 [4,1,0,7,0,0,6,0,2,8,3] [9] [] t72879 = true := by
  decide +kernel
def t72878 : CertTree := (.conflictDup 5 7 8 11)
theorem t72878_ok : checkTreeNode 12 85 10 [4,1,0,7,0,8,6,0,2,9,3] [] [] t72878 = true := by
  decide +kernel
def t72877 : CertTree := (.dual 48 [(2,p 0x5cb5245a902d4722394834518828c2),(1,p 0x2e5a922d481e31482c418820c2),(2,p 0x2e5a922d481e314824418820c2),(3,p 0x172d491a29481c318818c2),(1,p 0xb528294a)] [])
theorem t72877_ok : checkTreeNode 12 85 10 [4,1,0,7,0,8,6,9,2,0,3] [] [] t72877 = true := by
  decide +kernel
def t72876 : CertTree := (.branch false t110903 [(2,t110904),(7,t110905),(9,t110906)])
theorem t72876_ok : checkTreeNode 12 85 10 [4,1,0,7,9,8,6,0,2,0,3] [] [] t72876 = true := by
  dsimp only [t72876, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t110903_ok,t110904_ok,t110905_ok,t110906_ok]
  decide +kernel
def t72875 : CertTree := (.conflictDup 0 3 5 7)
theorem t72875_ok : checkTreeNode 12 85 10 [4,1,9,7,0,8,6,0,2,0,3] [] [] t72875 = true := by
  decide +kernel
def t72874 : CertTree := (.dual 48 [(2,p 0x172d492e5a0e250622394834518828c2),(1,p 0x172d492e4a0e21061e31482c418820c2),(2,p 0x172d492e420e21061e314824418820c2),(3,p 0xb96a49121071a29481c318818c2),(1,p 0x16a508420294a)] [])
theorem t72874_ok : checkTreeNode 12 85 10 [4,1,0,7,0,8,6,0,2,0,3] [9] [] t72874 = true := by
  decide +kernel
def t72873 : CertTree := (.branch false t110899 [(2,t110900),(5,t110901),(7,t110902)])
theorem t72873_ok : checkTreeNode 12 85 10 [4,1,0,7,8,0,6,0,2,9,3] [] [] t72873 = true := by
  dsimp only [t72873, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t110899_ok,t110900_ok,t110901_ok,t110902_ok]
  decide +kernel
def t72872 : CertTree := (.conflictDup 3 5 6 8)
theorem t72872_ok : checkTreeNode 12 85 10 [4,1,0,7,8,0,6,9,2,0,3] [] [] t72872 = true := by
  decide +kernel
def t72871 : CertTree := (.conflictDup 3 5 5 7)
theorem t72871_ok : checkTreeNode 12 85 10 [4,1,0,7,8,9,6,0,2,0,3] [] [] t72871 = true := by
  decide +kernel
def t72870 : CertTree := (.dual 48 [(2,p 0x2e5a925cb41c99062873103186),(1,p 0x172d492e4a0e4473143188),(2,p 0x172d492e420e4473143188),(3,p 0xb96a49121071e318a),(1,p 0x16a508420318c)] [])
theorem t72870_ok : checkTreeNode 12 85 10 [4,1,9,7,8,0,6,0,2,0,3] [] [] t72870 = true := by
  decide +kernel
def t72869 : CertTree := (.dual 48 [(2,p 0x172d492e5a0e4c8314398834518828c2),(1,p 0x172d492e4a0e44731431882c418820c2),(2,p 0x172d492e420e447314318824418820c2),(3,p 0xb96a49121071e318a1c318818c2),(1,p 0x16a508420318c)] [])
theorem t72869_ok : checkTreeNode 12 85 10 [4,1,0,7,8,0,6,0,2,0,3] [9] [] t72869 = true := by
  decide +kernel
def t39426 : CertTree := (.conflictDup 5 7 8 11)
theorem t39426_ok : checkTreeNode 12 85 9 [4,1,0,0,0,7,6,0,2,8,3] [] [] t39426 = true := by
  decide +kernel
def t39425 : CertTree := (.dual 48 [(2,p 0xb96a48b5205a8e44f34518828c2),(1,p 0x5cb5245a903cd2c418820c2),(2,p 0x5cb5245a903cd24418820c2),(3,p 0x2e5a9234b1c318818c2),(1,p 0x2d4a162108)] [])
theorem t39425_ok : checkTreeNode 12 85 9 [4,1,0,0,0,7,6,8,2,0,3] [] [] t39425 = true := by
  decide +kernel
def t39424 : CertTree := (.branch false t72904 [(2,t72905),(3,t72906),(7,t72907),(9,t72908)])
theorem t39424_ok : checkTreeNode 12 85 9 [4,1,0,0,8,7,6,0,2,0,3] [] [] t39424 = true := by
  dsimp only [t39424, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t72904_ok,t72905_ok,t72906_ok,t72907_ok,t72908_ok]
  decide +kernel
def t39423 : CertTree := (.branch false t72899 [(2,t72900),(4,t72901),(7,t72902),(9,t72903)])
theorem t39423_ok : checkTreeNode 12 85 9 [4,1,0,8,0,7,6,0,2,0,3] [] [] t39423 = true := by
  dsimp only [t39423, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t72899_ok,t72900_ok,t72901_ok,t72902_ok,t72903_ok]
  decide +kernel
def t39422 : CertTree := (.conflictDup 0 3 5 7)
theorem t39422_ok : checkTreeNode 12 85 9 [4,1,8,0,0,7,6,0,2,0,3] [] [] t39422 = true := by
  decide +kernel
def t39421 : CertTree := (.dual 48 [(2,p 0x2e5a925cb41c4a0c44f34518828c2),(1,p 0x2e5a925c941c420c3cd2c418820c2),(2,p 0x2e5a925c841c420c3cd24418820c2),(3,p 0x172d4922420e34b1c318818c2),(1,p 0x5a942108162108)] [])
theorem t39421_ok : checkTreeNode 12 85 9 [4,1,0,0,0,7,6,0,2,0,3] [8] [] t39421 = true := by
  decide +kernel
def t39420 : CertTree := (.branch false t72894 [(2,t72895),(3,t72896),(5,t72897),(7,t72898)])
theorem t39420_ok : checkTreeNode 12 85 9 [4,1,0,0,7,0,6,0,2,8,3] [] [] t39420 = true := by
  dsimp only [t39420, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t72894_ok,t72895_ok,t72896_ok,t72897_ok,t72898_ok]
  decide +kernel
def t39419 : CertTree := (.dual 48 [(2,p 0x172d4916a40b51c990628f34518828c2),(1,p 0xb96a48b52088e628d2c418820c2),(2,p 0xb96a48b52088e628d24418820c2),(3,p 0x5cb52478c628b1c318818c2),(1,p 0x16a5063182108)] [])
theorem t39419_ok : checkTreeNode 12 85 9 [4,1,0,0,7,0,6,8,2,0,3] [] [] t39419 = true := by
  decide +kernel
def t39418 : CertTree := (.branch false t72889 [(2,t72890),(3,t72891),(7,t72892),(9,t72893)])
theorem t39418_ok : checkTreeNode 12 85 9 [4,1,0,0,7,8,6,0,2,0,3] [] [] t39418 = true := by
  dsimp only [t39418, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t72889_ok,t72890_ok,t72891_ok,t72892_ok,t72893_ok]
  decide +kernel
def t39417 : CertTree := (.branch false t72884 [(2,t72885),(5,t72886),(7,t72887),(9,t72888)])
theorem t39417_ok : checkTreeNode 12 85 9 [4,1,0,8,7,0,6,0,2,0,3] [] [] t39417 = true := by
  dsimp only [t39417, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t72884_ok,t72885_ok,t72886_ok,t72887_ok,t72888_ok]
  decide +kernel
def t39416 : CertTree := (.dual 4 [(1,p 0xb96a49325071e398a2c420c2104)] [])
theorem t39416_ok : checkTreeNode 12 85 9 [4,1,8,0,7,0,6,0,2,0,3] [] [] t39416 = true := by
  decide +kernel
def t39415 : CertTree := (.dual 48 [(2,p 0x2e5a925cb41c990628f34518828c2),(1,p 0x2e5a925c941c88e628d2c418820c2),(2,p 0x2e5a925c841c88e628d24418820c2),(3,p 0x2e5a9244841c78c628b1c318818c2),(1,p 0x2d4a1084063182108)] [])
theorem t39415_ok : checkTreeNode 12 85 9 [4,1,0,0,7,0,6,0,2,0,3] [8] [] t39415 = true := by
  decide +kernel
def t39414 : CertTree := (.branch false t72879 [(2,t72880),(4,t72881),(5,t72882),(7,t72883)])
theorem t39414_ok : checkTreeNode 12 85 9 [4,1,0,7,0,0,6,0,2,8,3] [] [] t39414 = true := by
  dsimp only [t39414, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t72879_ok,t72880_ok,t72881_ok,t72882_ok,t72883_ok]
  decide +kernel
def t39413 : CertTree := (.dual 48 [(2,p 0x172d4916a40b51c9a2394834518828c2),(1,p 0xb96a48b52089e31482c418820c2),(2,p 0xb96a48b52089e314824418820c2),(3,p 0x5cb52479a29481c318818c2),(1,p 0x2d4a1a294a)] [])
theorem t39413_ok : checkTreeNode 12 85 9 [4,1,0,7,0,0,6,8,2,0,3] [] [] t39413 = true := by
  decide +kernel
def t39412 : CertTree := (.branch false t72874 [(2,t72875),(4,t72876),(7,t72877),(9,t72878)])
theorem t39412_ok : checkTreeNode 12 85 9 [4,1,0,7,0,8,6,0,2,0,3] [] [] t39412 = true := by
  dsimp only [t39412, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t72874_ok,t72875_ok,t72876_ok,t72877_ok,t72878_ok]
  decide +kernel
def t39411 : CertTree := (.branch false t72869 [(2,t72870),(5,t72871),(7,t72872),(9,t72873)])
theorem t39411_ok : checkTreeNode 12 85 9 [4,1,0,7,8,0,6,0,2,0,3] [] [] t39411 = true := by
  dsimp only [t39411, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t72869_ok,t72870_ok,t72871_ok,t72872_ok,t72873_ok]
  decide +kernel
def t39410 : CertTree := (.dual 48 [(2,p 0x172d492e5a0e4d11ca40c51852882942),(1,p 0x5cb524b9283913c62902946),(2,p 0x2e5a925c841c89e3148),(3,p 0x2e5a9244841c79a2948),(1,p 0x5a9421081a294a)] [])
theorem t39410_ok : checkTreeNode 12 85 9 [4,1,8,7,0,0,6,0,2,0,3] [] [] t39410 = true := by
  decide +kernel
def t39409 : CertTree := (.dual 48 [(2,p 0x2e5a925cb41c9a2394834518828c2),(1,p 0x2e5a925c941c89e31482c418820c2),(2,p 0x2e5a925c841c89e314824418820c2),(3,p 0x2e5a9244841c79a29481c318818c2),(1,p 0x5a9421081a294a)] [])
theorem t39409_ok : checkTreeNode 12 85 9 [4,1,0,7,0,0,6,0,2,0,3] [8] [] t39409 = true := by
  decide +kernel
def t19565 : CertTree := (.dual 8 [(1,p 0xb92838f34b24418818c2),(1,p 0x12840f34b1c318818c2),(2,p 0x6962108)] [])
theorem t19565_ok : checkTreeNode 12 85 8 [4,1,0,0,0,0,6,0,2,7,3] [] [] t19565 = true := by
  decide +kernel
def t19564 : CertTree := (.dual 48 [(2,p 0x2e5a922d4816a39344f34518828c2),(1,p 0x172d4916a4113cd2c418820c2),(2,p 0x172d4916a4113cd24418820c2),(3,p 0xb96a48f34b1c318818c2),(1,p 0xb5286962108)] [])
theorem t19564_ok : checkTreeNode 12 85 8 [4,1,0,0,0,0,6,7,2,0,3] [] [] t19564 = true := by
  decide +kernel
def t19563 : CertTree := (.branch false t39421 [(2,t39422),(3,t39423),(4,t39424),(7,t39425),(9,t39426)])
theorem t19563_ok : checkTreeNode 12 85 8 [4,1,0,0,0,7,6,0,2,0,3] [] [] t19563 = true := by
  dsimp only [t19563, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t39421_ok,t39422_ok,t39423_ok,t39424_ok,t39425_ok,t39426_ok]
  decide +kernel
def t19562 : CertTree := (.branch false t39415 [(2,t39416),(3,t39417),(5,t39418),(7,t39419),(9,t39420)])
theorem t19562_ok : checkTreeNode 12 85 8 [4,1,0,0,7,0,6,0,2,0,3] [] [] t19562 = true := by
  dsimp only [t19562, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t39415_ok,t39416_ok,t39417_ok,t39418_ok,t39419_ok,t39420_ok]
  decide +kernel
def t19561 : CertTree := (.branch false t39409 [(2,t39410),(4,t39411),(5,t39412),(7,t39413),(9,t39414)])
theorem t19561_ok : checkTreeNode 12 85 8 [4,1,0,7,0,0,6,0,2,0,3] [] [] t19561 = true := by
  dsimp only [t19561, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t39409_ok,t39410_ok,t39411_ok,t39412_ok,t39413_ok,t39414_ok]
  decide +kernel
def t19560 : CertTree := (.dual 10001 [(357,p 0x2e5a925cb41c9a278c41852082902),(714,p 0x2e5a924c941c79e58841842082102),(358,p 0x2e5a924c841c79e58841842082102),(714,p 0x2e5a924c841c79a2108)] [])
theorem t19560_ok : checkTreeNode 12 85 8 [4,1,7,0,0,0,6,0,2,0,3] [] [] t19560 = true := by
  decide +kernel
def t19559 : CertTree := (.dual 48 [(2,p 0x5cb524b96839344f34518828c2),(1,p 0x5cb524b9283913cd2c418820c2),(2,p 0x5cb524b9083913cd24418820c2),(3,p 0x5cb524890838f34b1c318818c2),(1,p 0x16a5084206962108)] [])
theorem t19559_ok : checkTreeNode 12 85 8 [4,1,0,0,0,0,6,0,2,0,3] [7] [] t19559 = true := by
  decide +kernel
def t9018 : CertTree := (.conflictDup 1 3 9 11)
theorem t9018_ok : checkTreeNode 12 85 7 [3,1,6,0,0,0,0,0,0,2,5] [] [] t9018 = true := by
  decide +kernel
def t9017 : CertTree := (.dual 48 [(2,p 0x5d75d344f34518828c2),(1,p 0x5d74d13cd2c418820c2),(2,p 0x5d74513cd24418820c2),(3,p 0x5d144f34b1c318818c2),(1,p 0x89e6962108)] [])
theorem t9017_ok : checkTreeNode 12 85 7 [3,1,0,0,0,0,0,0,0,2,5] [6] [] t9017 = true := by
  decide +kernel
def t8976 : CertTree := (.dual 1 [(1,p 0x2279a59218c6)] [])
theorem t8976_ok : checkTreeNode 12 85 7 [4,1,0,0,0,0,0,0,2,6,3] [] [] t8976 = true := by
  decide +kernel
def t8975 : CertTree := (.dual 9997 [(370,p 0x5cb5245a9055344d2c418820c2),(741,p 0x5cb5245a904d13cd2c418820c2),(370,p 0x5cb5245a904d13cd24418820c2),(371,p 0x294a1a294a)] [])
theorem t8975_ok : checkTreeNode 12 85 7 [4,1,0,0,0,0,0,6,2,0,3] [] [] t8975 = true := by
  decide +kernel
def t8974 : CertTree := (.branch false t19559 [(2,t19560),(3,t19561),(4,t19562),(5,t19563),(7,t19564),(9,t19565)])
theorem t8974_ok : checkTreeNode 12 85 7 [4,1,0,0,0,0,6,0,2,0,3] [] [] t8974 = true := by
  dsimp only [t8974, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t19559_ok,t19560_ok,t19561_ok,t19562_ok,t19563_ok,t19564_ok,t19565_ok]
  decide +kernel
end Pure12L85
