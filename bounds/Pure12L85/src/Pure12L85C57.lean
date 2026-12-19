import Pure12L85C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000

namespace Pure12L85
open LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge
open LeapsInBounds.Golomb
def t161445 : CertTree := (.dual 10002 [(714,p 0x22394834418820c2),(715,p 0x1e314824418820c2)] [])
theorem t161445_ok : checkTreeNode 12 85 13 [1,7,0,3,0,2,11,12,6,4,5] [] [] t161445 = true := by
  decide +kernel
def t161444 : CertTree := (.conflictDup 3 5 8 11)
theorem t161444_ok : checkTreeNode 12 85 13 [1,7,0,3,12,2,11,0,6,4,5] [] [] t161444 = true := by
  decide +kernel
def t161443 : CertTree := (.conflictDup 2 4 8 11)
theorem t161443_ok : checkTreeNode 12 85 13 [1,7,12,3,0,2,11,0,6,4,5] [] [] t161443 = true := by
  decide +kernel
def t161442 : CertTree := (.dual 48 [(2,p 0x2e5a0e250622394834518828c2),(1,p 0x2e4a0e21061e31482c418820c2),(2,p 0x2e420e21061e314824418820c2),(3,p 0x1121071a29481c318818c2),(1,p 0x8420294a)] [])
theorem t161442_ok : checkTreeNode 12 85 13 [1,7,0,3,0,2,11,0,6,4,5] [12] [] t161442 = true := by
  decide +kernel
def t161441 : CertTree := (.conflictDup 6 8 8 11)
theorem t161441_ok : checkTreeNode 12 85 13 [1,6,0,3,0,2,8,12,11,4,5] [] [] t161441 = true := by
  decide +kernel
def t161440 : CertTree := (.conflictDup 3 5 8 10)
theorem t161440_ok : checkTreeNode 12 85 13 [1,6,0,3,12,2,8,0,11,4,5] [] [] t161440 = true := by
  decide +kernel
def t161439 : CertTree := (.conflictDup 2 4 8 10)
theorem t161439_ok : checkTreeNode 12 85 13 [1,6,12,3,0,2,8,0,11,4,5] [] [] t161439 = true := by
  decide +kernel
def t161438 : CertTree := (.dual 48 [(2,p 0x2e5a0e250622394834518828c2),(1,p 0x2e4a0e21061e31482c418820c2),(2,p 0x2e420e21061e314824418820c2),(3,p 0x1121071a29481c318818c2),(1,p 0x8420294a)] [])
theorem t161438_ok : checkTreeNode 12 85 13 [1,6,0,3,0,2,8,0,11,4,5] [12] [] t161438 = true := by
  decide +kernel
def t161437 : CertTree := (.conflictDup 5 8 8 11)
theorem t161437_ok : checkTreeNode 12 85 13 [1,6,0,3,0,2,8,11,12,4,5] [] [] t161437 = true := by
  decide +kernel
def t161436 : CertTree := (.dual 10001 [(119,p 0xb96940b49c5a4c3c718830c2),(476,p 0xb96940b49c5a4c34618820c2),(715,p 0x2e4a5024418818c2)] [])
theorem t161436_ok : checkTreeNode 12 85 13 [1,6,0,3,12,2,8,11,0,4,5] [] [] t161436 = true := by
  decide +kernel
def t161435 : CertTree := (.conflictDup 0 3 6 8)
theorem t161435_ok : checkTreeNode 12 85 13 [1,6,12,3,0,2,8,11,0,4,5] [] [] t161435 = true := by
  decide +kernel
def t161434 : CertTree := (.dual 48 [(2,p 0x5cb4a05a4e252622394834518828c2),(1,p 0x2e5a5025271e31482c418820c2),(2,p 0x172d281e314824418820c2),(3,p 0x2d291a29481c318818c2),(1,p 0x294a)] [])
theorem t161434_ok : checkTreeNode 12 85 13 [1,6,0,3,0,2,8,11,0,4,5] [12] [] t161434 = true := by
  decide +kernel
def t123194 : CertTree := (.dual 10001 [(435,p 0x1524e61e39482c418820c2),(869,p 0x1320e61a314824418820c2),(870,p 0x1e39cc34629020c6)] [])
theorem t123194_ok : checkTreeNode 12 85 12 [1,7,0,3,0,2,0,11,6,4,5] [] [] t123194 = true := by
  decide +kernel
def t123193 : CertTree := (.branch false t161442 [(2,t161443),(4,t161444),(7,t161445)])
theorem t123193_ok : checkTreeNode 12 85 12 [1,7,0,3,0,2,11,0,6,4,5] [] [] t123193 = true := by
  dsimp only [t123193, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t161442_ok,t161443_ok,t161444_ok,t161445_ok]
  decide +kernel
def t123192 : CertTree := (.dual 2 [(1,p 0x113c739820c6)] [])
theorem t123192_ok : checkTreeNode 12 85 12 [1,7,0,3,11,2,0,0,6,4,5] [] [] t123192 = true := by
  decide +kernel
def t123191 : CertTree := (.dual 5 [(1,p 0x55120e61e3148)] [])
theorem t123191_ok : checkTreeNode 12 85 12 [1,7,11,3,0,2,0,0,6,4,5] [] [] t123191 = true := by
  decide +kernel
def t123190 : CertTree := (.dual 48 [(2,p 0x5d724e622394834518828c2),(1,p 0x5d320e61e31482c418820c2),(2,p 0x5d120e61e314824418820c2),(3,p 0x4511ce61a29481c318818c2),(1,p 0x44739c294a)] [])
theorem t123190_ok : checkTreeNode 12 85 12 [1,7,0,3,0,2,0,0,6,4,5] [11] [] t123190 = true := by
  decide +kernel
def t123189 : CertTree := (.dual 7 [(1,p 0x1e39482c418820c2)] [])
theorem t123189_ok : checkTreeNode 12 85 12 [1,6,0,3,0,2,11,10,8,4,5] [] [] t123189 = true := by
  decide +kernel
def t123188 : CertTree := (.dual 2 [(1,p 0x3c739820c6)] [])
theorem t123188_ok : checkTreeNode 12 85 12 [1,6,0,3,11,2,0,10,8,4,5] [] [] t123188 = true := by
  decide +kernel
def t123187 : CertTree := (.conflictDup 1 3 8 11)
theorem t123187_ok : checkTreeNode 12 85 12 [1,6,11,3,0,2,0,10,8,4,5] [] [] t123187 = true := by
  decide +kernel
def t123186 : CertTree := (.dual 48 [(2,p 0x1724e622394834518828c2),(1,p 0x1320e61e31482c418820c2),(2,p 0x1120e61e314824418820c2),(3,p 0x111ce61a29481c318818c2),(1,p 0x739c294a)] [])
theorem t123186_ok : checkTreeNode 12 85 12 [1,6,0,3,0,2,0,10,8,4,5] [11] [] t123186 = true := by
  decide +kernel
def t123185 : CertTree := (.branch false t161438 [(2,t161439),(4,t161440),(7,t161441)])
theorem t123185_ok : checkTreeNode 12 85 12 [1,6,0,3,0,2,8,0,11,4,5] [] [] t123185 = true := by
  dsimp only [t123185, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t161438_ok,t161439_ok,t161440_ok,t161441_ok]
  decide +kernel
def t123184 : CertTree := (.branch false t161434 [(2,t161435),(4,t161436),(8,t161437)])
theorem t123184_ok : checkTreeNode 12 85 12 [1,6,0,3,0,2,8,11,0,4,5] [] [] t123184 = true := by
  dsimp only [t123184, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t161434_ok,t161435_ok,t161436_ok,t161437_ok]
  decide +kernel
def t123183 : CertTree := (.dual 50 [(3,p 0x5d72d0716830841442083c618828c2),(2,p 0x174c841c420c2c418820c2),(6,p 0x4a52)] [])
theorem t123183_ok : checkTreeNode 12 85 12 [1,6,0,3,11,2,8,0,0,4,5] [] [] t123183 = true := by
  decide +kernel
def t123182 : CertTree := (.dual 5 [(1,p 0xbaa420e21061e3148)] [])
theorem t123182_ok : checkTreeNode 12 85 12 [1,6,11,3,0,2,8,0,0,4,5] [] [] t123182 = true := by
  decide +kernel
def t123181 : CertTree := (.dual 48 [(2,p 0xbae5a0e250622394834518828c2),(1,p 0xbae4a0e21061e31482c418820c2),(2,p 0xbae420e21061e314824418820c2),(3,p 0x5d121071a29481c318818c2),(1,p 0x8420294a)] [])
theorem t123181_ok : checkTreeNode 12 85 12 [1,6,0,3,0,2,8,0,0,4,5] [11] [] t123181 = true := by
  decide +kernel
def t86245 : CertTree := (.branch false t123190 [(2,t123191),(4,t123192),(6,t123193),(7,t123194)])
theorem t86245_ok : checkTreeNode 12 85 11 [1,7,0,3,0,2,0,0,6,4,5] [] [] t86245 = true := by
  dsimp only [t86245, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t123190_ok,t123191_ok,t123192_ok,t123193_ok,t123194_ok]
  decide +kernel
def t86244 : CertTree := (.branch false t123186 [(2,t123187),(4,t123188),(6,t123189)])
theorem t86244_ok : checkTreeNode 12 85 11 [1,6,0,3,0,2,0,10,8,4,5] [] [] t86244 = true := by
  dsimp only [t86244, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t123186_ok,t123187_ok,t123188_ok,t123189_ok]
  decide +kernel
def t86243 : CertTree := (.conflictDup 5 7 8 10)
theorem t86243_ok : checkTreeNode 12 85 11 [1,6,0,3,0,2,10,0,8,4,5] [] [] t86243 = true := by
  decide +kernel
def t86242 : CertTree := (.conflictDup 4 6 8 10)
theorem t86242_ok : checkTreeNode 12 85 11 [1,6,0,3,10,2,0,0,8,4,5] [] [] t86242 = true := by
  decide +kernel
def t86241 : CertTree := (.conflictDup 0 3 8 11)
theorem t86241_ok : checkTreeNode 12 85 11 [1,6,10,3,0,2,0,0,8,4,5] [] [] t86241 = true := by
  decide +kernel
def t86240 : CertTree := (.dual 48 [(2,p 0x5d724e622394834518828c2),(1,p 0x5d320e61e31482c418820c2),(2,p 0x5d120e61e314824418820c2),(3,p 0x4511ce61a29481c318818c2),(1,p 0x44739c294a)] [])
theorem t86240_ok : checkTreeNode 12 85 11 [1,6,0,3,0,2,0,0,8,4,5] [10] [] t86240 = true := by
  decide +kernel
def t86239 : CertTree := (.branch false t123181 [(2,t123182),(4,t123183),(7,t123184),(8,t123185)])
theorem t86239_ok : checkTreeNode 12 85 11 [1,6,0,3,0,2,8,0,0,4,5] [] [] t86239 = true := by
  dsimp only [t86239, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t123181_ok,t123182_ok,t123183_ok,t123184_ok,t123185_ok]
  decide +kernel
def t50398 : CertTree := (.advance 8 10 t86245)
theorem t50398_ok : checkTreeNode 12 85 10 [1,7,0,3,0,2,0,0,6,4,5] [] [] t50398 = true := by
  dsimp only [t50398, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t86245_ok]
  decide +kernel
def t50397 : CertTree := (.branch false t86240 [(2,t86241),(4,t86242),(6,t86243),(7,t86244)])
theorem t50397_ok : checkTreeNode 12 85 10 [1,6,0,3,0,2,0,0,8,4,5] [] [] t50397 = true := by
  dsimp only [t50397, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t86240_ok,t86241_ok,t86242_ok,t86243_ok,t86244_ok]
  decide +kernel
def t50396 : CertTree := (.advance 5 7 t86239)
theorem t50396_ok : checkTreeNode 12 85 10 [1,6,0,3,0,2,8,0,0,4,5] [] [] t50396 = true := by
  dsimp only [t50396, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t86239_ok]
  decide +kernel
def t26220 : CertTree := (.advance 9 11 t50398)
theorem t26220_ok : checkTreeNode 12 85 9 [1,7,0,3,0,2,0,0,6,4,5] [] [] t26220 = true := by
  dsimp only [t26220, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t50398_ok]
  decide +kernel
def t26219 : CertTree := (.advance 9 11 t50397)
theorem t26219_ok : checkTreeNode 12 85 9 [1,6,0,3,0,2,0,0,8,4,5] [] [] t26219 = true := by
  dsimp only [t26219, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t50397_ok]
  decide +kernel
def t26218 : CertTree := (.dual 10003 [(417,p 0xb9694172ce622414834618830c2),(833,p 0xb96941120e61e314824418820c2)] [])
theorem t26218_ok : checkTreeNode 12 85 9 [1,6,0,3,0,2,0,8,0,4,5] [] [] t26218 = true := by
  decide +kernel
def t26217 : CertTree := (.advance 9 11 t50396)
theorem t26217_ok : checkTreeNode 12 85 9 [1,6,0,3,0,2,8,0,0,4,5] [] [] t26217 = true := by
  dsimp only [t26217, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t50396_ok]
  decide +kernel
def t26216 : CertTree := (.dual 12 [(1,p 0xbaea94730839441c834618830c2)] [])
theorem t26216_ok : checkTreeNode 12 85 9 [1,6,0,3,8,2,0,0,0,4,5] [] [] t26216 = true := by
  decide +kernel
def t26215 : CertTree := (.dual 5 [(1,p 0x1755120e61e3148)] [])
theorem t26215_ok : checkTreeNode 12 85 9 [1,6,8,3,0,2,0,0,0,4,5] [] [] t26215 = true := by
  decide +kernel
def t26214 : CertTree := (.dual 48 [(2,p 0x175d724e622394834518828c2),(1,p 0x175d320e61e31482c418820c2),(2,p 0x175d120e61e314824418820c2),(3,p 0x174511ce61a29481c318818c2),(1,p 0x44739c294a)] [])
theorem t26214_ok : checkTreeNode 12 85 9 [1,6,0,3,0,2,0,0,0,4,5] [8] [] t26214 = true := by
  decide +kernel
def t12925 : CertTree := (.dual 10000 [(256,p 0x2a49cc3c72905922082),(1026,p 0x2641cc3c62905922082),(513,p 0x2239cc34629048a1082),(641,p 0xa1082)] [])
theorem t12925_ok : checkTreeNode 12 85 8 [1,0,0,3,0,2,0,7,6,4,5] [] [] t12925 = true := by
  decide +kernel
def t12924 : CertTree := (.conflictDup 5 7 9 11)
theorem t12924_ok : checkTreeNode 12 85 8 [1,0,0,3,0,2,7,0,6,4,5] [] [] t12924 = true := by
  decide +kernel
def t12923 : CertTree := (.conflictDup 4 6 9 11)
theorem t12923_ok : checkTreeNode 12 85 8 [1,0,0,3,7,2,0,0,6,4,5] [] [] t12923 = true := by
  decide +kernel
def t12922 : CertTree := (.conflictDup 2 4 8 10)
theorem t12922_ok : checkTreeNode 12 85 8 [1,0,7,3,0,2,0,0,6,4,5] [] [] t12922 = true := by
  decide +kernel
def t12921 : CertTree := (.advance 0 2 t26220)
theorem t12921_ok : checkTreeNode 12 85 8 [1,7,0,3,0,2,0,0,6,4,5] [] [] t12921 = true := by
  dsimp only [t12921, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t26220_ok]
  decide +kernel
def t12920 : CertTree := (.dual 48 [(2,p 0xbae49cc4472906962882),(1,p 0xba641cc3c62905922082),(2,p 0xba241cc3c62904922082),(3,p 0x8a239cc34529038e1882),(1,p 0x2239ce14a50a1082)] [])
theorem t12920_ok : checkTreeNode 12 85 8 [1,0,0,3,0,2,0,0,6,4,5] [7] [] t12920 = true := by
  decide +kernel
def t12919 : CertTree := (.branch false t26214 [(2,t26215),(4,t26216),(6,t26217),(7,t26218),(8,t26219)])
theorem t12919_ok : checkTreeNode 12 85 8 [1,6,0,3,0,2,0,0,0,4,5] [] [] t12919 = true := by
  dsimp only [t12919, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t26214_ok,t26215_ok,t26216_ok,t26217_ok,t26218_ok,t26219_ok]
  decide +kernel
def t5639 : CertTree := (.branch false t12920 [(1,t12921),(2,t12922),(4,t12923),(6,t12924),(7,t12925)])
theorem t5639_ok : checkTreeNode 12 85 7 [1,0,0,3,0,2,0,0,6,4,5] [] [] t5639 = true := by
  dsimp only [t5639, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t12920_ok,t12921_ok,t12922_ok,t12923_ok,t12924_ok,t12925_ok]
  decide +kernel
def t5638 : CertTree := (.dual 10005 [(227,p 0x172d282a51cc44829069a3082),(228,p 0x172d282a51cc4482906922082),(909,p 0x172d282241cc3c62904922082)] [])
theorem t5638_ok : checkTreeNode 12 85 7 [1,0,0,3,0,2,0,6,0,4,5] [] [] t5638 = true := by
  decide +kernel
def t5637 : CertTree := (.dual 10003 [(667,p 0x175ca41c4a0c3c72904922082),(1000,p 0x174c841c420c3c72904922082)] [])
theorem t5637_ok : checkTreeNode 12 85 7 [1,0,0,3,0,2,6,0,0,4,5] [] [] t5637 = true := by
  decide +kernel
def t5636 : CertTree := (.conflictDup 3 5 9 11)
theorem t5636_ok : checkTreeNode 12 85 7 [1,0,0,3,6,2,0,0,0,4,5] [] [] t5636 = true := by
  decide +kernel
def t5635 : CertTree := (.conflictDup 2 4 9 11)
theorem t5635_ok : checkTreeNode 12 85 7 [1,0,6,3,0,2,0,0,0,4,5] [] [] t5635 = true := by
  decide +kernel
def t5634 : CertTree := (.advance 0 2 t12919)
theorem t5634_ok : checkTreeNode 12 85 7 [1,6,0,3,0,2,0,0,0,4,5] [] [] t5634 = true := by
  dsimp only [t5634, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t12919_ok]
  decide +kernel
def t5633 : CertTree := (.dual 48 [(2,p 0x2ebae49cc4472906962882),(1,p 0x2eba641cc3c62905922082),(2,p 0x2eba241cc3c62904922082),(3,p 0x2e8a239cc34529038e1882),(1,p 0x2239ce14a50a1082)] [])
theorem t5633_ok : checkTreeNode 12 85 7 [1,0,0,3,0,2,0,0,0,4,5] [6] [] t5633 = true := by
  decide +kernel
def t2044 : CertTree := (.branch false t5633 [(1,t5634),(2,t5635),(4,t5636),(6,t5637),(7,t5638),(8,t5639)])
theorem t2044_ok : checkTreeNode 12 85 6 [1,0,0,3,0,2,0,0,0,4,5] [] [] t2044 = true := by
  dsimp only [t2044, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t5633_ok,t5634_ok,t5635_ok,t5636_ok,t5637_ok,t5638_ok,t5639_ok]
  decide +kernel
def t2043 : CertTree := (.dual 6 [(1,p 0xb96b50b5a4ba241cc3c72904922082)] [])
theorem t2043_ok : checkTreeNode 12 85 6 [1,0,0,3,0,2,0,0,5,4,0] [] [] t2043 = true := by
  decide +kernel
def t2042 : CertTree := (.dual 6 [(1,p 0xb96b5172d282241cc3c72904922082)] [])
theorem t2042_ok : checkTreeNode 12 85 6 [1,0,0,3,0,2,0,5,0,4,0] [] [] t2042 = true := by
  decide +kernel
def t2041 : CertTree := (.dual 6 [(1,p 0xb96b5175c841c420c3c72904922082)] [])
theorem t2041_ok : checkTreeNode 12 85 6 [1,0,0,3,0,2,5,0,0,4,0] [] [] t2041 = true := by
  decide +kernel
def t2040 : CertTree := (.dual 6 [(1,p 0xb96b5175d120e60e72873904922082)] [])
theorem t2040_ok : checkTreeNode 12 85 6 [1,0,0,3,5,2,0,0,0,4,0] [] [] t2040 = true := by
  decide +kernel
def t2039 : CertTree := (.dual 6 [(1,p 0x5cb5a8bae890730f1ca4122082)] [])
theorem t2039_ok : checkTreeNode 12 85 6 [1,0,5,3,0,2,0,0,0,4,0] [] [] t2039 = true := by
  decide +kernel
def t2038 : CertTree := (.dual 10003 [(417,p 0xb96b5175d72ce622414834618830c2),(833,p 0xb96b51755120e61e314824418820c2),(833,p 0xb5ac4a52),(834,p 0x5ad6)] [])
theorem t2038_ok : checkTreeNode 12 85 6 [1,5,0,3,0,2,0,0,0,4,0] [] [] t2038 = true := by
  decide +kernel
def t2037 : CertTree := (.dual 48 [(2,p 0x172d6a2ebae49cc4472906962882),(1,p 0x172d6a2eba641cc3c62905922082),(2,p 0x172d6a2eba241cc3c62904922082),(3,p 0x172d6a2e8a239cc34529038e1882),(1,p 0x172d6a2239ce14a50a1082),(15,p 0x5ad6)] [])
theorem t2037_ok : checkTreeNode 12 85 6 [1,0,0,3,0,2,0,0,0,4,0] [5] [] t2037 = true := by
  decide +kernel
def t571 : CertTree := (.branch false t2037 [(1,t2038),(2,t2039),(4,t2040),(6,t2041),(7,t2042),(8,t2043),(10,t2044)])
theorem t571_ok : checkTreeNode 12 85 5 [1,0,0,3,0,2,0,0,0,4,0] [] [] t571 = true := by
  dsimp only [t571, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t2037_ok,t2038_ok,t2039_ok,t2040_ok,t2041_ok,t2042_ok,t2043_ok,t2044_ok]
  decide +kernel
end Pure12L85
