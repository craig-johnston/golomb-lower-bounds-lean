import Pure12L85C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000

namespace Pure12L85
open LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge
open LeapsInBounds.Golomb
def t208047 : CertTree := (.conflictDup 4 7 8 11)
theorem t208047_ok : checkTreeNode 12 85 15 [2,3,10,0,8,1,14,6,12,7,4] [] [] t208047 = true := by
  decide +kernel
def t208046 : CertTree := (.conflictDup 3 6 8 11)
theorem t208046_ok : checkTreeNode 12 85 15 [2,3,10,14,8,1,0,6,12,7,4] [] [] t208046 = true := by
  decide +kernel
def t208045 : CertTree := (.dual 48 [(2,p 0xb92730839478c41852082902),(1,p 0x990730739468a41842082102),(2,p 0x890730739468841842082102),(3,p 0x4473982908),(1,p 0x739c2108)] [])
theorem t208045_ok : checkTreeNode 12 85 15 [2,3,10,0,8,1,0,6,12,7,4] [14] [] t208045 = true := by
  decide +kernel
def t201426 : CertTree := (.branch false t208045 [(3,t208046),(6,t208047)])
theorem t201426_ok : checkTreeNode 12 85 14 [2,3,10,0,8,1,0,6,12,7,4] [] [] t201426 = true := by
  dsimp only [t201426, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t208045_ok,t208046_ok,t208047_ok]
  decide +kernel
def t186150 : CertTree := (.dual 7 [(1,p 0x22394824418820c2)] [])
theorem t186150_ok : checkTreeNode 12 85 13 [2,3,0,10,0,1,8,12,6,7,4] [] [] t186150 = true := by
  decide +kernel
def t186149 : CertTree := (.conflictDup 4 6 8 10)
theorem t186149_ok : checkTreeNode 12 85 13 [2,3,0,10,12,1,8,0,6,7,4] [] [] t186149 = true := by
  decide +kernel
def t186148 : CertTree := (.conflictDup 0 3 8 11)
theorem t186148_ok : checkTreeNode 12 85 13 [2,3,12,10,0,1,8,0,6,7,4] [] [] t186148 = true := by
  decide +kernel
def t186147 : CertTree := (.dual 48 [(2,p 0x2e5a0e250622394834518828c2),(1,p 0x2e4a0e21061e31482c418820c2),(2,p 0x2e420e21061e314824418820c2),(3,p 0x1121071a29481c318818c2),(1,p 0x8420294a)] [])
theorem t186147_ok : checkTreeNode 12 85 13 [2,3,0,10,0,1,8,0,6,7,4] [12] [] t186147 = true := by
  decide +kernel
def t186146 : CertTree := (.dual 5 [(1,p 0x1e314824418818c2)] [])
theorem t186146_ok : checkTreeNode 12 85 13 [2,3,0,8,0,1,9,12,6,7,4] [] [] t186146 = true := by
  decide +kernel
def t186145 : CertTree := (.conflictDup 4 6 8 10)
theorem t186145_ok : checkTreeNode 12 85 13 [2,3,0,8,12,1,9,0,6,7,4] [] [] t186145 = true := by
  decide +kernel
def t186144 : CertTree := (.conflictDup 0 3 8 11)
theorem t186144_ok : checkTreeNode 12 85 13 [2,3,12,8,0,1,9,0,6,7,4] [] [] t186144 = true := by
  decide +kernel
def t186143 : CertTree := (.dual 48 [(2,p 0x2e5a0e250622394834518828c2),(1,p 0x2e4a0e21061e31482c418820c2),(2,p 0x2e420e21061e314824418820c2),(3,p 0x1121071a29481c318818c2),(1,p 0x8420294a)] [])
theorem t186143_ok : checkTreeNode 12 85 13 [2,3,0,8,0,1,9,0,6,7,4] [12] [] t186143 = true := by
  decide +kernel
def t186142 : CertTree := (.conflictDup 4 7 8 11)
theorem t186142_ok : checkTreeNode 12 85 13 [2,3,0,0,8,1,12,6,10,7,4] [] [] t186142 = true := by
  decide +kernel
def t186141 : CertTree := (.conflictDup 3 6 8 11)
theorem t186141_ok : checkTreeNode 12 85 13 [2,3,0,12,8,1,0,6,10,7,4] [] [] t186141 = true := by
  decide +kernel
def t186140 : CertTree := (.conflictDup 0 3 8 10)
theorem t186140_ok : checkTreeNode 12 85 13 [2,3,12,0,8,1,0,6,10,7,4] [] [] t186140 = true := by
  decide +kernel
def t186139 : CertTree := (.dual 48 [(2,p 0x1724e610728f34518828c2),(1,p 0x1320e60e728d2c418820c2),(2,p 0x1120e60e728d24418820c2),(3,p 0x88e730b1c318818c2),(1,p 0x739c2108)] [])
theorem t186139_ok : checkTreeNode 12 85 13 [2,3,0,0,8,1,0,6,10,7,4] [12] [] t186139 = true := by
  decide +kernel
def t186138 : CertTree := (.advance 1 3 t201426)
theorem t186138_ok : checkTreeNode 12 85 13 [2,3,10,0,8,1,0,6,12,7,4] [] [] t186138 = true := by
  dsimp only [t186138, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t201426_ok]
  decide +kernel
def t186137 : CertTree := (.conflictDup 1 3 5 7)
theorem t186137_ok : checkTreeNode 12 85 13 [2,3,10,0,8,1,12,6,0,7,4] [] [] t186137 = true := by
  decide +kernel
def t186136 : CertTree := (.dual 8 [(1,p 0x5cb4a0990730839439c8),(1,p 0x4a52)] [])
theorem t186136_ok : checkTreeNode 12 85 13 [2,3,10,12,8,1,0,6,0,7,4] [] [] t186136 = true := by
  decide +kernel
def t186135 : CertTree := (.dual 48 [(2,p 0x5cb4a0b92730839478c41852082902),(1,p 0x5cb4a0990730739468a41842082102),(2,p 0x5cb4a0890730739468841842082102),(3,p 0x5a524473982908),(1,p 0x739c2108)] [])
theorem t186135_ok : checkTreeNode 12 85 13 [2,3,10,0,8,1,0,6,0,7,4] [12] [] t186135 = true := by
  decide +kernel
def t157311 : CertTree := (.branch false t186147 [(2,t186148),(4,t186149),(7,t186150)])
theorem t157311_ok : checkTreeNode 12 85 12 [2,3,0,10,0,1,8,0,6,7,4] [] [] t157311 = true := by
  dsimp only [t157311, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t186147_ok,t186148_ok,t186149_ok,t186150_ok]
  decide +kernel
def t157310 : CertTree := (.branch false t186143 [(2,t186144),(4,t186145),(7,t186146)])
theorem t157310_ok : checkTreeNode 12 85 12 [2,3,0,8,0,1,9,0,6,7,4] [] [] t157310 = true := by
  dsimp only [t157310, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t186143_ok,t186144_ok,t186145_ok,t186146_ok]
  decide +kernel
def t157309 : CertTree := (.conflictDup 4 7 8 11)
theorem t157309_ok : checkTreeNode 12 85 12 [2,3,0,0,7,1,11,10,6,9,4] [] [] t157309 = true := by
  decide +kernel
def t157308 : CertTree := (.conflictDup 3 6 8 11)
theorem t157308_ok : checkTreeNode 12 85 12 [2,3,0,11,7,1,0,10,6,9,4] [] [] t157308 = true := by
  decide +kernel
def t157307 : CertTree := (.conflictDup 0 3 7 9)
theorem t157307_ok : checkTreeNode 12 85 12 [2,3,11,0,7,1,0,10,6,9,4] [] [] t157307 = true := by
  decide +kernel
def t157306 : CertTree := (.dual 48 [(2,p 0x1724e610728f34518828c2),(1,p 0x1320e60e728d2c418820c2),(2,p 0x1120e60e728d24418820c2),(3,p 0x88e730b1c318818c2),(1,p 0x739c2108)] [])
theorem t157306_ok : checkTreeNode 12 85 12 [2,3,0,0,7,1,0,10,6,9,4] [11] [] t157306 = true := by
  decide +kernel
def t157305 : CertTree := (.dual 10001 [(714,p 0x2241482c418820c2),(715,p 0x1e314824418820c2)] [])
theorem t157305_ok : checkTreeNode 12 85 12 [2,3,0,7,0,1,9,11,6,8,4] [] [] t157305 = true := by
  decide +kernel
def t157304 : CertTree := (.conflictDup 4 6 9 11)
theorem t157304_ok : checkTreeNode 12 85 12 [2,3,0,7,11,1,9,0,6,8,4] [] [] t157304 = true := by
  decide +kernel
def t157303 : CertTree := (.conflictDup 2 4 8 11)
theorem t157303_ok : checkTreeNode 12 85 12 [2,3,11,7,0,1,9,0,6,8,4] [] [] t157303 = true := by
  decide +kernel
def t157302 : CertTree := (.dual 48 [(2,p 0x2e5a0e250622394834518828c2),(1,p 0x2e4a0e21061e31482c418820c2),(2,p 0x2e420e21061e314824418820c2),(3,p 0x1121071a29481c318818c2),(1,p 0x8420294a)] [])
theorem t157302_ok : checkTreeNode 12 85 12 [2,3,0,7,0,1,9,0,6,8,4] [11] [] t157302 = true := by
  decide +kernel
def t157301 : CertTree := (.branch false t186139 [(2,t186140),(3,t186141),(6,t186142)])
theorem t157301_ok : checkTreeNode 12 85 12 [2,3,0,0,8,1,0,6,10,7,4] [] [] t157301 = true := by
  dsimp only [t157301, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t186139_ok,t186140_ok,t186141_ok,t186142_ok]
  decide +kernel
def t157300 : CertTree := (.branch false t186135 [(3,t186136),(6,t186137),(8,t186138)])
theorem t157300_ok : checkTreeNode 12 85 12 [2,3,10,0,8,1,0,6,0,7,4] [] [] t157300 = true := by
  dsimp only [t157300, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t186135_ok,t186136_ok,t186137_ok,t186138_ok]
  decide +kernel
def t117415 : CertTree := (.dual 48 [(2,p 0x44f34518828c2),(1,p 0x3cd2c418820c2),(2,p 0x3cd24418820c2),(3,p 0x34b1c318818c2),(1,p 0x162108)] [])
theorem t117415_ok : checkTreeNode 12 85 11 [2,3,0,0,0,1,8,10,6,7,4] [] [] t117415 = true := by
  decide +kernel
def t117414 : CertTree := (.conflictDup 4 6 9 11)
theorem t117414_ok : checkTreeNode 12 85 11 [2,3,0,0,10,1,8,0,6,7,4] [] [] t117414 = true := by
  decide +kernel
def t117413 : CertTree := (.advance 9 11 t157311)
theorem t117413_ok : checkTreeNode 12 85 11 [2,3,0,10,0,1,8,0,6,7,4] [] [] t117413 = true := by
  dsimp only [t117413, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t157311_ok]
  decide +kernel
def t117412 : CertTree := (.conflictDup 1 3 8 10)
theorem t117412_ok : checkTreeNode 12 85 11 [2,3,10,0,0,1,8,0,6,7,4] [] [] t117412 = true := by
  decide +kernel
def t117411 : CertTree := (.dual 48 [(2,p 0x5cb41c4a0c44f34518828c2),(1,p 0x5c941c420c3cd2c418820c2),(2,p 0x5c841c420c3cd24418820c2),(3,p 0x22420e34b1c318818c2),(1,p 0x2108162108)] [])
theorem t117411_ok : checkTreeNode 12 85 11 [2,3,0,0,0,1,8,0,6,7,4] [10] [] t117411 = true := by
  decide +kernel
def t117410 : CertTree := (.conflictDup 5 7 9 11)
theorem t117410_ok : checkTreeNode 12 85 11 [2,3,0,8,0,1,10,9,6,7,4] [] [] t117410 = true := by
  decide +kernel
def t117409 : CertTree := (.conflictDup 4 6 9 11)
theorem t117409_ok : checkTreeNode 12 85 11 [2,3,0,8,10,1,0,9,6,7,4] [] [] t117409 = true := by
  decide +kernel
def t117408 : CertTree := (.conflictDup 1 3 8 10)
theorem t117408_ok : checkTreeNode 12 85 11 [2,3,10,8,0,1,0,9,6,7,4] [] [] t117408 = true := by
  decide +kernel
def t117407 : CertTree := (.dual 48 [(2,p 0x1724e622394834518828c2),(1,p 0x1320e61e31482c418820c2),(2,p 0x1120e61e314824418820c2),(3,p 0x111ce61a29481c318818c2),(1,p 0x739c294a)] [])
theorem t117407_ok : checkTreeNode 12 85 11 [2,3,0,8,0,1,0,9,6,7,4] [10] [] t117407 = true := by
  decide +kernel
def t117406 : CertTree := (.advance 9 11 t157310)
theorem t117406_ok : checkTreeNode 12 85 11 [2,3,0,8,0,1,9,0,6,7,4] [] [] t117406 = true := by
  dsimp only [t117406, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t157310_ok]
  decide +kernel
def t117405 : CertTree := (.dual 48 [(2,p 0x44f34518828c2),(1,p 0x3cd2c418820c2),(2,p 0x3cd24418820c2),(3,p 0x34b1c318818c2),(1,p 0x162108)] [])
theorem t117405_ok : checkTreeNode 12 85 11 [2,3,0,0,0,1,7,10,6,9,4] [] [] t117405 = true := by
  decide +kernel
def t117404 : CertTree := (.dual 4 [(1,p 0x13210710830d24318818c2)] [])
theorem t117404_ok : checkTreeNode 12 85 11 [2,3,0,0,10,1,7,0,6,9,4] [] [] t117404 = true := by
  decide +kernel
def t117403 : CertTree := (.dual 9999 [(145,p 0x2e5a0e2d062641483c718838c2),(869,p 0x2a4a0e25061e394824418820c2),(435,p 0x26420e21061e314824418820c2)] [])
theorem t117403_ok : checkTreeNode 12 85 11 [2,3,0,10,0,1,7,0,6,9,4] [] [] t117403 = true := by
  decide +kernel
def t117402 : CertTree := (.conflictDup 1 3 9 11)
theorem t117402_ok : checkTreeNode 12 85 11 [2,3,10,0,0,1,7,0,6,9,4] [] [] t117402 = true := by
  decide +kernel
def t117401 : CertTree := (.dual 48 [(2,p 0x5cb41c4a0c44f34518828c2),(1,p 0x5c941c420c3cd2c418820c2),(2,p 0x5c841c420c3cd24418820c2),(3,p 0x22420e34b1c318818c2),(1,p 0x2108162108)] [])
theorem t117401_ok : checkTreeNode 12 85 11 [2,3,0,0,0,1,7,0,6,9,4] [10] [] t117401 = true := by
  decide +kernel
def t117400 : CertTree := (.branch false t157306 [(2,t157307),(3,t157308),(6,t157309)])
theorem t117400_ok : checkTreeNode 12 85 11 [2,3,0,0,7,1,0,10,6,9,4] [] [] t117400 = true := by
  dsimp only [t117400, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t157306_ok,t157307_ok,t157308_ok,t157309_ok]
  decide +kernel
def t117399 : CertTree := (.dual 3 [(1,p 0x12840d1c318818c2)] [])
theorem t117399_ok : checkTreeNode 12 85 11 [2,3,0,0,7,1,10,0,6,9,4] [] [] t117399 = true := by
  decide +kernel
def t117398 : CertTree := (.dual 3 [(1,p 0x133c739839ca1c318818c2)] [])
theorem t117398_ok : checkTreeNode 12 85 11 [2,3,0,10,7,1,0,0,6,9,4] [] [] t117398 = true := by
  decide +kernel
def t117397 : CertTree := (.conflictDup 1 3 9 11)
theorem t117397_ok : checkTreeNode 12 85 11 [2,3,10,0,7,1,0,0,6,9,4] [] [] t117397 = true := by
  decide +kernel
def t117396 : CertTree := (.dual 48 [(2,p 0x5d724e610728f34518828c2),(1,p 0x5d320e60e728d2c418820c2),(2,p 0x5d120e60e728d24418820c2),(3,p 0x2288e730b1c318818c2),(1,p 0x44739c2108)] [])
theorem t117396_ok : checkTreeNode 12 85 11 [2,3,0,0,7,1,0,0,6,9,4] [10] [] t117396 = true := by
  decide +kernel
def t117395 : CertTree := (.dual 48 [(2,p 0x22394834518828c2),(1,p 0x1e31482c418820c2),(2,p 0x1e314824418820c2),(3,p 0x1a29481c318818c2),(1,p 0x294a)] [])
theorem t117395_ok : checkTreeNode 12 85 11 [2,3,0,7,0,1,10,9,6,8,4] [] [] t117395 = true := by
  decide +kernel
def t117394 : CertTree := (.conflictDup 3 6 8 11)
theorem t117394_ok : checkTreeNode 12 85 11 [2,3,0,7,10,1,0,9,6,8,4] [] [] t117394 = true := by
  decide +kernel
def t117393 : CertTree := (.conflictDup 0 3 7 9)
theorem t117393_ok : checkTreeNode 12 85 11 [2,3,10,7,0,1,0,9,6,8,4] [] [] t117393 = true := by
  decide +kernel
def t117392 : CertTree := (.dual 48 [(2,p 0x1724e622394834518828c2),(1,p 0x1320e61e31482c418820c2),(2,p 0x1120e61e314824418820c2),(3,p 0x111ce61a29481c318818c2),(1,p 0x739c294a)] [])
theorem t117392_ok : checkTreeNode 12 85 11 [2,3,0,7,0,1,0,9,6,8,4] [10] [] t117392 = true := by
  decide +kernel
def t117391 : CertTree := (.branch false t157302 [(2,t157303),(4,t157304),(7,t157305)])
theorem t117391_ok : checkTreeNode 12 85 11 [2,3,0,7,0,1,9,0,6,8,4] [] [] t117391 = true := by
  dsimp only [t117391, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t157302_ok,t157303_ok,t157304_ok,t157305_ok]
  decide +kernel
def t117390 : CertTree := (.advance 9 11 t157301)
theorem t117390_ok : checkTreeNode 12 85 11 [2,3,0,0,8,1,0,6,10,7,4] [] [] t117390 = true := by
  dsimp only [t117390, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t157301_ok]
  decide +kernel
def t117389 : CertTree := (.conflictDup 5 7 9 11)
theorem t117389_ok : checkTreeNode 12 85 11 [2,3,0,0,8,1,10,6,0,7,4] [] [] t117389 = true := by
  decide +kernel
def t117388 : CertTree := (.dual 9999 [(417,p 0x5cb4a0b96730939441c834618830c2),(416,p 0x5cb4a0992730839439c834618830c2),(1250,p 0x4a52)] [])
theorem t117388_ok : checkTreeNode 12 85 11 [2,3,0,10,8,1,0,6,0,7,4] [] [] t117388 = true := by
  decide +kernel
def t117387 : CertTree := (.advance 9 11 t157300)
theorem t117387_ok : checkTreeNode 12 85 11 [2,3,10,0,8,1,0,6,0,7,4] [] [] t117387 = true := by
  dsimp only [t117387, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t157300_ok]
  decide +kernel
def t117386 : CertTree := (.dual 48 [(2,p 0xb96941724e610728f34518828c2),(1,p 0xb96941320e60e728d2c418820c2),(2,p 0xb96941120e60e728d24418820c2),(3,p 0xb4a488e730b1c318818c2),(1,p 0x739c2108)] [])
theorem t117386_ok : checkTreeNode 12 85 11 [2,3,0,0,8,1,0,6,0,7,4] [10] [] t117386 = true := by
  decide +kernel
def t78512 : CertTree := (.branch false t117411 [(2,t117412),(3,t117413),(4,t117414),(7,t117415)])
theorem t78512_ok : checkTreeNode 12 85 10 [2,3,0,0,0,1,8,0,6,7,4] [] [] t78512 = true := by
  dsimp only [t78512, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t117411_ok,t117412_ok,t117413_ok,t117414_ok,t117415_ok]
  decide +kernel
def t78511 : CertTree := (.branch false t117407 [(2,t117408),(4,t117409),(6,t117410)])
theorem t78511_ok : checkTreeNode 12 85 10 [2,3,0,8,0,1,0,9,6,7,4] [] [] t78511 = true := by
  dsimp only [t78511, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t117407_ok,t117408_ok,t117409_ok,t117410_ok]
  decide +kernel
def t78510 : CertTree := (.advance 5 7 t117406)
theorem t78510_ok : checkTreeNode 12 85 10 [2,3,0,8,0,1,9,0,6,7,4] [] [] t78510 = true := by
  dsimp only [t78510, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t117406_ok]
  decide +kernel
def t78509 : CertTree := (.conflictDup 3 5 8 11)
theorem t78509_ok : checkTreeNode 12 85 10 [2,3,0,8,9,1,0,0,6,7,4] [] [] t78509 = true := by
  decide +kernel
def t78508 : CertTree := (.conflictDup 2 4 8 11)
theorem t78508_ok : checkTreeNode 12 85 10 [2,3,9,8,0,1,0,0,6,7,4] [] [] t78508 = true := by
  decide +kernel
def t78507 : CertTree := (.dual 48 [(2,p 0x5d724e622394834518828c2),(1,p 0x5d320e61e31482c418820c2),(2,p 0x5d120e61e314824418820c2),(3,p 0x4511ce61a29481c318818c2),(1,p 0x44739c294a)] [])
theorem t78507_ok : checkTreeNode 12 85 10 [2,3,0,8,0,1,0,0,6,7,4] [9] [] t78507 = true := by
  decide +kernel
def t78506 : CertTree := (.branch false t117401 [(2,t117402),(3,t117403),(4,t117404),(7,t117405)])
theorem t78506_ok : checkTreeNode 12 85 10 [2,3,0,0,0,1,7,0,6,9,4] [] [] t78506 = true := by
  dsimp only [t78506, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t117401_ok,t117402_ok,t117403_ok,t117404_ok,t117405_ok]
  decide +kernel
def t78505 : CertTree := (.dual 48 [(2,p 0xb96a48b5205a8e44f34518828c2),(1,p 0x5cb5245a903cd2c418820c2),(2,p 0x5cb5245a903cd24418820c2),(3,p 0x2e5a9234b1c318818c2),(1,p 0x2d4a162108)] [])
theorem t78505_ok : checkTreeNode 12 85 10 [2,3,0,0,0,1,7,9,6,0,4] [] [] t78505 = true := by
  decide +kernel
def t78504 : CertTree := (.dual 10002 [(417,p 0x172d492e5a0e250612828f34618828c2),(1666,p 0x5cb524990838d1c318818c2)] [])
theorem t78504_ok : checkTreeNode 12 85 10 [2,3,0,0,9,1,7,0,6,0,4] [] [] t78504 = true := by
  decide +kernel
def t78503 : CertTree := (.dual 9997 [(392,p 0x172d492e5a0e2d062641483c718838c2),(588,p 0x172d492a4a0e25061e314824418820c2),(589,p 0xa52818c6)] [])
theorem t78503_ok : checkTreeNode 12 85 10 [2,3,0,9,0,1,7,0,6,0,4] [] [] t78503 = true := by
  decide +kernel
def t78502 : CertTree := (.dual 10006 [(163,p 0x172d492e5a0e2d062688e41872083902),(894,p 0x172d492a4a0e25061e68841842082102),(1301,p 0x2e529221081a2108)] [])
theorem t78502_ok : checkTreeNode 12 85 10 [2,3,9,0,0,1,7,0,6,0,4] [] [] t78502 = true := by
  decide +kernel
def t78501 : CertTree := (.dual 48 [(2,p 0x2e5a925cb41c4a0c44f34518828c2),(1,p 0x2e5a925c941c420c3cd2c418820c2),(2,p 0x2e5a925c841c420c3cd24418820c2),(3,p 0x172d4922420e34b1c318818c2),(1,p 0x5a942108162108)] [])
theorem t78501_ok : checkTreeNode 12 85 10 [2,3,0,0,0,1,7,0,6,0,4] [9] [] t78501 = true := by
  decide +kernel
def t78500 : CertTree := (.branch false t117396 [(2,t117397),(3,t117398),(6,t117399),(7,t117400)])
theorem t78500_ok : checkTreeNode 12 85 10 [2,3,0,0,7,1,0,0,6,9,4] [] [] t78500 = true := by
  dsimp only [t78500, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t117396_ok,t117397_ok,t117398_ok,t117399_ok,t117400_ok]
  decide +kernel
def t78499 : CertTree := (.dual 10004 [(519,p 0x172d4916a4172ce612728f34618830c2),(222,p 0x172d4916a41324e610728f34618830c2),(370,p 0x5cb52478e73091c318818c2)] [])
theorem t78499_ok : checkTreeNode 12 85 10 [2,3,0,0,7,1,0,9,6,0,4] [] [] t78499 = true := by
  decide +kernel
def t78498 : CertTree := (.dual 10002 [(417,p 0x172d492e5a0e250612828f34618828c2),(1666,p 0x5cb524990838d1c318818c2)] [])
theorem t78498_ok : checkTreeNode 12 85 10 [2,3,0,0,7,1,9,0,6,0,4] [] [] t78498 = true := by
  decide +kernel
def t78497 : CertTree := (.dual 9996 [(256,p 0x172d492eb96730b39449c83c718838c2),(513,p 0x172d492e992730839439c834618830c2)] [])
theorem t78497_ok : checkTreeNode 12 85 10 [2,3,0,9,7,1,0,0,6,0,4] [] [] t78497 = true := by
  decide +kernel
def t78496 : CertTree := (.dual 9999 [(588,p 0x172d492ea92730939478c41862083102),(1177,p 0x172d492678e73073942908)] [])
theorem t78496_ok : checkTreeNode 12 85 10 [2,3,9,0,7,1,0,0,6,0,4] [] [] t78496 = true := by
  decide +kernel
def t78495 : CertTree := (.dual 48 [(2,p 0x2e5a925d724e610728f34518828c2),(1,p 0x2e5a925d320e60e728d2c418820c2),(2,p 0x2e5a925d120e60e728d24418820c2),(3,p 0x172d492288e730b1c318818c2),(1,p 0x5a9444739c2108)] [])
theorem t78495_ok : checkTreeNode 12 85 10 [2,3,0,0,7,1,0,0,6,0,4] [9] [] t78495 = true := by
  decide +kernel
def t78494 : CertTree := (.branch false t117392 [(2,t117393),(4,t117394),(6,t117395)])
theorem t78494_ok : checkTreeNode 12 85 10 [2,3,0,7,0,1,0,9,6,8,4] [] [] t78494 = true := by
  dsimp only [t78494, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t117392_ok,t117393_ok,t117394_ok,t117395_ok]
  decide +kernel
def t78493 : CertTree := (.advance 5 7 t117391)
theorem t78493_ok : checkTreeNode 12 85 10 [2,3,0,7,0,1,9,0,6,8,4] [] [] t78493 = true := by
  dsimp only [t78493, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t117391_ok]
  decide +kernel
def t78492 : CertTree := (.dual 4 [(1,p 0x99e39cc1c318818c2),(1,p 0x133c739818c6)] [])
theorem t78492_ok : checkTreeNode 12 85 10 [2,3,0,7,9,1,0,0,6,8,4] [] [] t78492 = true := by
  decide +kernel
def t78491 : CertTree := (.conflictDup 1 3 9 11)
theorem t78491_ok : checkTreeNode 12 85 10 [2,3,9,7,0,1,0,0,6,8,4] [] [] t78491 = true := by
  decide +kernel
def t78490 : CertTree := (.dual 48 [(2,p 0x5d724e622394834518828c2),(1,p 0x5d320e61e31482c418820c2),(2,p 0x5d120e61e314824418820c2),(3,p 0x4511ce61a29481c318818c2),(1,p 0x44739c294a)] [])
theorem t78490_ok : checkTreeNode 12 85 10 [2,3,0,7,0,1,0,0,6,8,4] [9] [] t78490 = true := by
  decide +kernel
def t78489 : CertTree := (.branch false t117386 [(2,t117387),(3,t117388),(6,t117389),(8,t117390)])
theorem t78489_ok : checkTreeNode 12 85 10 [2,3,0,0,8,1,0,6,0,7,4] [] [] t78489 = true := by
  dsimp only [t78489, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t117386_ok,t117387_ok,t117388_ok,t117389_ok,t117390_ok]
  decide +kernel
def t78488 : CertTree := (.dual 9996 [(333,p 0x172ce626414834618830c2),(1000,p 0x1120e61e314824418820c2)] [])
theorem t78488_ok : checkTreeNode 12 85 10 [2,3,0,8,0,1,0,6,9,7,4] [] [] t78488 = true := by
  decide +kernel
def t78487 : CertTree := (.dual 4999 [(111,p 0x5cb4a05a4e2d2626414834618830c2),(278,p 0x5cb4a04a4e252622314824418820c2),(333,p 0x1725281e314824418820c2)] [])
theorem t78487_ok : checkTreeNode 12 85 10 [2,3,0,8,0,1,9,6,0,7,4] [] [] t78487 = true := by
  decide +kernel
def t78486 : CertTree := (.dual 9997 [(833,p 0x5cb4a0b92730839441c834618830c2),(1667,p 0x4a52)] [])
theorem t78486_ok : checkTreeNode 12 85 10 [2,3,0,8,9,1,0,6,0,7,4] [] [] t78486 = true := by
  decide +kernel
def t78485 : CertTree := (.dual 10003 [(426,p 0x5cb4a0990730f18a40c51862882942),(106,p 0xb92941120e61a3148),(1596,p 0xb92941120e61a2948),(106,p 0x992941120e61a2948),(213,p 0x739c294a)] [])
theorem t78485_ok : checkTreeNode 12 85 10 [2,3,9,8,0,1,0,6,0,7,4] [] [] t78485 = true := by
  decide +kernel
def t78484 : CertTree := (.dual 48 [(2,p 0xb96941724e622394834518828c2),(1,p 0xb96941320e61e31482c418820c2),(2,p 0xb96941120e61e314824418820c2),(3,p 0x1694911ce61a29481c318818c2),(1,p 0x739c294a)] [])
theorem t78484_ok : checkTreeNode 12 85 10 [2,3,0,8,0,1,0,6,0,7,4] [9] [] t78484 = true := by
  decide +kernel
def t42704 : CertTree := (.dual 5 [(1,p 0x2241cc3cd24418818c2)] [])
theorem t42704_ok : checkTreeNode 12 85 9 [2,3,0,0,0,1,0,8,6,7,4] [] [] t42704 = true := by
  decide +kernel
def t42703 : CertTree := (.advance 5 7 t78512)
theorem t42703_ok : checkTreeNode 12 85 9 [2,3,0,0,0,1,8,0,6,7,4] [] [] t42703 = true := by
  dsimp only [t42703, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t78512_ok]
  decide +kernel
def t42702 : CertTree := (.dual 9 [(1,p 0x55120e60e728d1c318818c2),(2,p 0x2678e730d1c318818c2)] [])
theorem t42702_ok : checkTreeNode 12 85 9 [2,3,0,0,8,1,0,0,6,7,4] [] [] t42702 = true := by
  decide +kernel
def t42701 : CertTree := (.branch false t78507 [(2,t78508),(4,t78509),(6,t78510),(7,t78511)])
theorem t42701_ok : checkTreeNode 12 85 9 [2,3,0,8,0,1,0,0,6,7,4] [] [] t42701 = true := by
  dsimp only [t42701, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t78507_ok,t78508_ok,t78509_ok,t78510_ok,t78511_ok]
  decide +kernel
def t42700 : CertTree := (.conflictDup 1 3 9 11)
theorem t42700_ok : checkTreeNode 12 85 9 [2,3,8,0,0,1,0,0,6,7,4] [] [] t42700 = true := by
  decide +kernel
def t42699 : CertTree := (.dual 48 [(2,p 0xbae49cc44f34518828c2),(1,p 0xba641cc3cd2c418820c2),(2,p 0xba241cc3cd24418820c2),(3,p 0x8a239cc34b1c318818c2),(1,p 0x111ce7162108)] [])
theorem t42699_ok : checkTreeNode 12 85 9 [2,3,0,0,0,1,0,0,6,7,4] [8] [] t42699 = true := by
  decide +kernel
def t42698 : CertTree := (.dual 5 [(1,p 0x2241cc3cd24418818c2)] [])
theorem t42698_ok : checkTreeNode 12 85 9 [2,3,0,0,0,1,0,7,6,8,4] [] [] t42698 = true := by
  decide +kernel
def t42697 : CertTree := (.dual 48 [(2,p 0xb96a48b5205a8e44f34518828c2),(1,p 0x5cb5245a903cd2c418820c2),(2,p 0x5cb5245a903cd24418820c2),(3,p 0x2e5a9234b1c318818c2),(1,p 0x2d4a162108)] [])
theorem t42697_ok : checkTreeNode 12 85 9 [2,3,0,0,0,1,8,7,6,0,4] [] [] t42697 = true := by
  decide +kernel
def t42696 : CertTree := (.dual 10003 [(185,p 0x172d4916a4172ce612728f34618830c2),(556,p 0x172d4916a41528e612728f34618830c2),(370,p 0x5ca52478e73091c318818c2),(2593,p 0x5294)] [])
theorem t42696_ok : checkTreeNode 12 85 9 [2,3,0,0,8,1,0,7,6,0,4] [] [] t42696 = true := by
  decide +kernel
def t42695 : CertTree := (.dual 10003 [(278,p 0x172d4916a4172ce626494834618830c2),(1111,p 0x172d4916a41120e61e314824418820c2)] [])
theorem t42695_ok : checkTreeNode 12 85 9 [2,3,0,8,0,1,0,7,6,0,4] [] [] t42695 = true := by
  decide +kernel
def t42694 : CertTree := (.conflictDup 0 3 7 9)
theorem t42694_ok : checkTreeNode 12 85 9 [2,3,8,0,0,1,0,7,6,0,4] [] [] t42694 = true := by
  decide +kernel
def t42693 : CertTree := (.dual 48 [(2,p 0x2e5a922d482e49cc44f34518828c2),(1,p 0x2e5a922d482641cc3cd2c418820c2),(2,p 0x2e5a922d482241cc3cd24418820c2),(3,p 0x172d492239cc34b1c318818c2),(1,p 0x5a941ce7162108)] [])
theorem t42693_ok : checkTreeNode 12 85 9 [2,3,0,0,0,1,0,7,6,0,4] [8] [] t42693 = true := by
  decide +kernel
def t42692 : CertTree := (.branch false t78501 [(2,t78502),(3,t78503),(4,t78504),(7,t78505),(9,t78506)])
theorem t42692_ok : checkTreeNode 12 85 9 [2,3,0,0,0,1,7,0,6,0,4] [] [] t42692 = true := by
  dsimp only [t42692, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t78501_ok,t78502_ok,t78503_ok,t78504_ok,t78505_ok,t78506_ok]
  decide +kernel
def t42691 : CertTree := (.branch false t78495 [(2,t78496),(3,t78497),(6,t78498),(7,t78499),(9,t78500)])
theorem t42691_ok : checkTreeNode 12 85 9 [2,3,0,0,7,1,0,0,6,0,4] [] [] t42691 = true := by
  dsimp only [t42691, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t78495_ok,t78496_ok,t78497_ok,t78498_ok,t78499_ok,t78500_ok]
  decide +kernel
def t42690 : CertTree := (.branch false t78490 [(2,t78491),(4,t78492),(6,t78493),(7,t78494)])
theorem t42690_ok : checkTreeNode 12 85 9 [2,3,0,7,0,1,0,0,6,8,4] [] [] t42690 = true := by
  dsimp only [t42690, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t78490_ok,t78491_ok,t78492_ok,t78493_ok,t78494_ok]
  decide +kernel
def t42689 : CertTree := (.dual 10003 [(278,p 0x172d4916a4172ce626494834618830c2),(1111,p 0x172d4916a41120e61e314824418820c2)] [])
theorem t42689_ok : checkTreeNode 12 85 9 [2,3,0,7,0,1,0,8,6,0,4] [] [] t42689 = true := by
  decide +kernel
def t42688 : CertTree := (.dual 10002 [(1111,p 0x172d492a4a0e25061e394824418820c2),(556,p 0x172d4926420e21061e394824418820c2),(2222,p 0x5294)] [])
theorem t42688_ok : checkTreeNode 12 85 9 [2,3,0,7,0,1,8,0,6,0,4] [] [] t42688 = true := by
  decide +kernel
def t42687 : CertTree := (.dual 10002 [(741,p 0x172d492ea94730939439c834618830c2),(370,p 0xb96a4933c739839ca1c318818c2)] [])
theorem t42687_ok : checkTreeNode 12 85 9 [2,3,0,7,8,1,0,0,6,0,4] [] [] t42687 = true := by
  decide +kernel
def t42686 : CertTree := (.dual 10001 [(95,p 0x172d492e992730f1ca40c51862883142),(1048,p 0x5cb524ba641cc3c62902946),(95,p 0x5cb524aa641cc3c62902946),(667,p 0x2e5a924511ce61a2948)] [])
theorem t42686_ok : checkTreeNode 12 85 9 [2,3,8,7,0,1,0,0,6,0,4] [] [] t42686 = true := by
  decide +kernel
def t42685 : CertTree := (.dual 48 [(2,p 0x2e5a925d724e622394834518828c2),(1,p 0x2e5a925d320e61e31482c418820c2),(2,p 0x2e5a925d120e61e314824418820c2),(3,p 0x2e5a924511ce61a29481c318818c2),(1,p 0x5a9444739c294a)] [])
theorem t42685_ok : checkTreeNode 12 85 9 [2,3,0,7,0,1,0,0,6,0,4] [8] [] t42685 = true := by
  decide +kernel
def t42684 : CertTree := (.dual 5 [(1,p 0x2241cc3cd24418818c2)] [])
theorem t42684_ok : checkTreeNode 12 85 9 [2,3,0,0,0,1,0,6,8,7,4] [] [] t42684 = true := by
  decide +kernel
def t42683 : CertTree := (.dual 40 [(1,p 0xb96940b49c5a4c4d13c618830c2),(3,p 0xb96940949c4a4c44d24418820c2),(3,p 0x4a523491c318818c2)] [])
theorem t42683_ok : checkTreeNode 12 85 9 [2,3,0,0,0,1,8,6,0,7,4] [] [] t42683 = true := by
  decide +kernel
def t42682 : CertTree := (.advance 4 6 t78489)
theorem t42682_ok : checkTreeNode 12 85 9 [2,3,0,0,8,1,0,6,0,7,4] [] [] t42682 = true := by
  dsimp only [t42682, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t78489_ok]
  decide +kernel
def t42681 : CertTree := (.branch false t78484 [(2,t78485),(4,t78486),(6,t78487),(8,t78488)])
theorem t42681_ok : checkTreeNode 12 85 9 [2,3,0,8,0,1,0,6,0,7,4] [] [] t42681 = true := by
  dsimp only [t42681, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t78484_ok,t78485_ok,t78486_ok,t78487_ok,t78488_ok]
  decide +kernel
def t42680 : CertTree := (.conflictDup 1 3 9 11)
theorem t42680_ok : checkTreeNode 12 85 9 [2,3,8,0,0,1,0,6,0,7,4] [] [] t42680 = true := by
  decide +kernel
def t42679 : CertTree := (.dual 48 [(2,p 0x172d282e49cc44f34518828c2),(1,p 0x172d282641cc3cd2c418820c2),(2,p 0x172d282241cc3cd24418820c2),(3,p 0x2d292239cc34b1c318818c2),(1,p 0x1ce7162108)] [])
theorem t42679_ok : checkTreeNode 12 85 9 [2,3,0,0,0,1,0,6,0,7,4] [8] [] t42679 = true := by
  decide +kernel
def t42678 : CertTree := (.dual 5 [(1,p 0x2241cc3cd24418818c2)] [])
theorem t42678_ok : checkTreeNode 12 85 9 [2,3,0,0,0,1,0,6,7,8,4] [] [] t42678 = true := by
  decide +kernel
def t42677 : CertTree := (.dual 48 [(2,p 0xb96a48b5205a8e44f34518828c2),(1,p 0x5cb5245a903cd2c418820c2),(2,p 0x5cb5245a903cd24418820c2),(3,p 0x2e5a9234b1c318818c2),(1,p 0x2d4a162108)] [])
theorem t42677_ok : checkTreeNode 12 85 9 [2,3,0,0,0,1,8,6,7,0,4] [] [] t42677 = true := by
  decide +kernel
def t42676 : CertTree := (.dual 8 [(1,p 0x172d4916a41324e610728d34418820c2),(2,p 0x5294)] [])
theorem t42676_ok : checkTreeNode 12 85 9 [2,3,0,0,8,1,0,6,7,0,4] [] [] t42676 = true := by
  decide +kernel
def t42675 : CertTree := (.dual 10003 [(278,p 0x172d4916a4172ce626494834618830c2),(1111,p 0x172d4916a41120e61e314824418820c2)] [])
theorem t42675_ok : checkTreeNode 12 85 9 [2,3,0,8,0,1,0,6,7,0,4] [] [] t42675 = true := by
  decide +kernel
def t42674 : CertTree := (.conflictDup 0 3 7 9)
theorem t42674_ok : checkTreeNode 12 85 9 [2,3,8,0,0,1,0,6,7,0,4] [] [] t42674 = true := by
  decide +kernel
def t42673 : CertTree := (.dual 48 [(2,p 0x2e5a922d482e49cc44f34518828c2),(1,p 0x2e5a922d482641cc3cd2c418820c2),(2,p 0x2e5a922d482241cc3cd24418820c2),(3,p 0x172d492239cc34b1c318818c2),(1,p 0x5a941ce7162108)] [])
theorem t42673_ok : checkTreeNode 12 85 9 [2,3,0,0,0,1,0,6,7,0,4] [8] [] t42673 = true := by
  decide +kernel
def t21397 : CertTree := (.branch false t42699 [(2,t42700),(3,t42701),(4,t42702),(6,t42703),(7,t42704)])
theorem t21397_ok : checkTreeNode 12 85 8 [2,3,0,0,0,1,0,0,6,7,4] [] [] t21397 = true := by
  dsimp only [t21397, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t42699_ok,t42700_ok,t42701_ok,t42702_ok,t42703_ok,t42704_ok]
  decide +kernel
def t21396 : CertTree := (.branch false t42693 [(2,t42694),(3,t42695),(4,t42696),(6,t42697),(9,t42698)])
theorem t21396_ok : checkTreeNode 12 85 8 [2,3,0,0,0,1,0,7,6,0,4] [] [] t21396 = true := by
  dsimp only [t21396, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t42693_ok,t42694_ok,t42695_ok,t42696_ok,t42697_ok,t42698_ok]
  decide +kernel
def t21395 : CertTree := (.advance 5 7 t42692)
theorem t21395_ok : checkTreeNode 12 85 8 [2,3,0,0,0,1,7,0,6,0,4] [] [] t21395 = true := by
  dsimp only [t21395, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t42692_ok]
  decide +kernel
def t21394 : CertTree := (.advance 4 6 t42691)
theorem t21394_ok : checkTreeNode 12 85 8 [2,3,0,0,7,1,0,0,6,0,4] [] [] t21394 = true := by
  dsimp only [t21394, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t42691_ok]
  decide +kernel
def t21393 : CertTree := (.branch false t42685 [(2,t42686),(4,t42687),(6,t42688),(7,t42689),(9,t42690)])
theorem t21393_ok : checkTreeNode 12 85 8 [2,3,0,7,0,1,0,0,6,0,4] [] [] t21393 = true := by
  dsimp only [t21393, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t42685_ok,t42686_ok,t42687_ok,t42688_ok,t42689_ok,t42690_ok]
  decide +kernel
def t21392 : CertTree := (.dual 101 [(1,p 0x2e5a925d528e62678c41862083102),(1,p 0x2e5a925d324e61e68a41842082102),(4,p 0x2e5a925d320e61e68a41842082102),(1,p 0x2e5a925d320e61e68841842082102),(6,p 0x2e5a924d120e61e68841842082102),(11,p 0x2e52924cf1ce61a2108)] [])
theorem t21392_ok : checkTreeNode 12 85 8 [2,3,7,0,0,1,0,0,6,0,4] [] [] t21392 = true := by
  decide +kernel
def t21391 : CertTree := (.dual 48 [(2,p 0x5cb524bae49cc44f34518828c2),(1,p 0x5cb524ba641cc3cd2c418820c2),(2,p 0x5cb524ba241cc3cd24418820c2),(3,p 0x5cb5248a239cc34b1c318818c2),(1,p 0x16a5111ce7162108)] [])
theorem t21391_ok : checkTreeNode 12 85 8 [2,3,0,0,0,1,0,0,6,0,4] [7] [] t21391 = true := by
  decide +kernel
def t21390 : CertTree := (.branch false t42679 [(2,t42680),(3,t42681),(4,t42682),(6,t42683),(8,t42684)])
theorem t21390_ok : checkTreeNode 12 85 8 [2,3,0,0,0,1,0,6,0,7,4] [] [] t21390 = true := by
  dsimp only [t21390, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t42679_ok,t42680_ok,t42681_ok,t42682_ok,t42683_ok,t42684_ok]
  decide +kernel
def t21389 : CertTree := (.branch false t42673 [(2,t42674),(3,t42675),(4,t42676),(6,t42677),(9,t42678)])
theorem t21389_ok : checkTreeNode 12 85 8 [2,3,0,0,0,1,0,6,7,0,4] [] [] t21389 = true := by
  dsimp only [t21389, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t42673_ok,t42674_ok,t42675_ok,t42676_ok,t42677_ok,t42678_ok]
  decide +kernel
def t21388 : CertTree := (.dual 9998 [(526,p 0x2eb96940b49c5a4c45134618828c2),(263,p 0x2eb96940949c4a4c44d24418820c2),(702,p 0xba64a503491c318818c2),(176,p 0x2e4a522c91c318818c2),(701,p 0xb5282108)] [])
theorem t21388_ok : checkTreeNode 12 85 8 [2,3,0,0,0,1,7,6,0,0,4] [] [] t21388 = true := by
  decide +kernel
def t21387 : CertTree := (.dual 10003 [(370,p 0x2eb9694172ce612729134618830c2),(371,p 0x2eb96941528e612728f34618830c2),(1111,p 0x5494a418c6),(2222,p 0x5294)] [])
theorem t21387_ok : checkTreeNode 12 85 8 [2,3,0,0,7,1,0,6,0,0,4] [] [] t21387 = true := by
  decide +kernel
def t21386 : CertTree := (.dual 10003 [(417,p 0x2eb9694172ce622414834618830c2),(833,p 0x2eb96941120e61e314824418820c2)] [])
theorem t21386_ok : checkTreeNode 12 85 8 [2,3,0,7,0,1,0,6,0,0,4] [] [] t21386 = true := by
  decide +kernel
def t21385 : CertTree := (.dual 10002 [(1429,p 0x2eb94941120e61e68841842082102),(1428,p 0x2e992940f1ce61a2108)] [])
theorem t21385_ok : checkTreeNode 12 85 8 [2,3,7,0,0,1,0,6,0,0,4] [] [] t21385 = true := by
  decide +kernel
def t21384 : CertTree := (.dual 48 [(2,p 0x5d72d282e49cc44f34518828c2),(1,p 0x5d72d282641cc3cd2c418820c2),(2,p 0x5d72d282241cc3cd24418820c2),(3,p 0x172d292239cc34b1c318818c2),(1,p 0x5a941ce7162108)] [])
theorem t21384_ok : checkTreeNode 12 85 8 [2,3,0,0,0,1,0,6,0,0,4] [7] [] t21384 = true := by
  decide +kernel
def t10243 : CertTree := (.branch false t21391 [(2,t21392),(3,t21393),(4,t21394),(6,t21395),(7,t21396),(9,t21397)])
theorem t10243_ok : checkTreeNode 12 85 7 [2,3,0,0,0,1,0,0,6,0,4] [] [] t10243 = true := by
  dsimp only [t10243, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t21391_ok,t21392_ok,t21393_ok,t21394_ok,t21395_ok,t21396_ok,t21397_ok]
  decide +kernel
def t10242 : CertTree := (.branch false t21384 [(2,t21385),(3,t21386),(4,t21387),(6,t21388),(8,t21389),(9,t21390)])
theorem t10242_ok : checkTreeNode 12 85 7 [2,3,0,0,0,1,0,6,0,0,4] [] [] t10242 = true := by
  dsimp only [t10242, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t21384_ok,t21385_ok,t21386_ok,t21387_ok,t21388_ok,t21389_ok,t21390_ok]
  decide +kernel
end Pure12L85
