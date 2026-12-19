import Pure12L85C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000

namespace Pure12L85
open LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge
open LeapsInBounds.Golomb
def t207778 : CertTree := (.conflictDup 4 7 7 11)
theorem t207778_ok : checkTreeNode 12 85 15 [3,5,0,1,12,7,10,14,9,2,4] [] [] t207778 = true := by
  decide +kernel
def t207777 : CertTree := (.conflictDup 2 4 8 11)
theorem t207777_ok : checkTreeNode 12 85 15 [3,5,14,1,12,7,10,0,9,2,4] [] [] t207777 = true := by
  decide +kernel
def t207776 : CertTree := (.dual 48 [(2,p 0xb968389418420a34518828c2),(1,p 0x5c941c420c2c418820c2),(2,p 0x5c841c420c24418820c2),(3,p 0x22420e1c318818c2),(1,p 0x4210)] [])
theorem t207776_ok : checkTreeNode 12 85 15 [3,5,0,1,12,7,10,0,9,2,4] [14] [] t207776 = true := by
  decide +kernel
def t201046 : CertTree := (.branch false t207776 [(2,t207777),(7,t207778)])
theorem t201046_ok : checkTreeNode 12 85 14 [3,5,0,1,12,7,10,0,9,2,4] [] [] t201046 = true := by
  dsimp only [t201046, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t207776_ok,t207777_ok,t207778_ok]
  decide +kernel
def t185208 : CertTree := (.dual 7 [(1,p 0x1e39482c418820c2)] [])
theorem t185208_ok : checkTreeNode 12 85 13 [3,5,0,1,0,7,10,12,9,2,4] [] [] t185208 = true := by
  decide +kernel
def t185207 : CertTree := (.advance 3 5 t201046)
theorem t185207_ok : checkTreeNode 12 85 13 [3,5,0,1,12,7,10,0,9,2,4] [] [] t185207 = true := by
  dsimp only [t185207, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t201046_ok]
  decide +kernel
def t185206 : CertTree := (.conflictDup 1 3 5 7)
theorem t185206_ok : checkTreeNode 12 85 13 [3,5,12,1,0,7,10,0,9,2,4] [] [] t185206 = true := by
  decide +kernel
def t185205 : CertTree := (.dual 48 [(2,p 0x2e5a0e250622394834518828c2),(1,p 0x2e4a0e21061e31482c418820c2),(2,p 0x2e420e21061e314824418820c2),(3,p 0x1121071a29481c318818c2),(1,p 0x8420294a)] [])
theorem t185205_ok : checkTreeNode 12 85 13 [3,5,0,1,0,7,10,0,9,2,4] [12] [] t185205 = true := by
  decide +kernel
def t185204 : CertTree := (.conflictDup 4 6 7 9)
theorem t185204_ok : checkTreeNode 12 85 13 [4,2,0,1,12,7,11,10,9,5,3] [] [] t185204 = true := by
  decide +kernel
def t185203 : CertTree := (.conflictDup 1 3 8 10)
theorem t185203_ok : checkTreeNode 12 85 13 [4,2,12,1,0,7,11,10,9,5,3] [] [] t185203 = true := by
  decide +kernel
def t185202 : CertTree := (.dual 48 [(2,p 0x22394834518828c2),(1,p 0x1e31482c418820c2),(2,p 0x1e314824418820c2),(3,p 0x1a29481c318818c2),(1,p 0x294a)] [])
theorem t185202_ok : checkTreeNode 12 85 13 [4,2,0,1,0,7,11,10,9,5,3] [12] [] t185202 = true := by
  decide +kernel
def t185201 : CertTree := (.conflictDup 3 7 7 11)
theorem t185201_ok : checkTreeNode 12 85 13 [4,2,0,1,12,7,9,11,10,5,3] [] [] t185201 = true := by
  decide +kernel
def t185200 : CertTree := (.conflictDup 0 3 8 11)
theorem t185200_ok : checkTreeNode 12 85 13 [4,2,12,1,0,7,9,11,10,5,3] [] [] t185200 = true := by
  decide +kernel
def t185199 : CertTree := (.dual 48 [(2,p 0x22394834518828c2),(1,p 0x1e31482c418820c2),(2,p 0x1e314824418820c2),(3,p 0x1a29481c318818c2),(1,p 0x294a)] [])
theorem t185199_ok : checkTreeNode 12 85 13 [4,2,0,1,0,7,9,11,10,5,3] [12] [] t185199 = true := by
  decide +kernel
def t156321 : CertTree := (.branch false t185205 [(2,t185206),(4,t185207),(7,t185208)])
theorem t156321_ok : checkTreeNode 12 85 12 [3,5,0,1,0,7,10,0,9,2,4] [] [] t156321 = true := by
  dsimp only [t156321, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t185205_ok,t185206_ok,t185207_ok,t185208_ok]
  decide +kernel
def t156320 : CertTree := (.conflictDup 5 7 8 11)
theorem t156320_ok : checkTreeNode 12 85 12 [3,5,0,1,0,7,10,9,11,2,4] [] [] t156320 = true := by
  decide +kernel
def t156319 : CertTree := (.conflictDup 3 6 6 8)
theorem t156319_ok : checkTreeNode 12 85 12 [3,5,0,1,11,7,10,9,0,2,4] [] [] t156319 = true := by
  decide +kernel
def t156318 : CertTree := (.conflictDup 0 3 6 8)
theorem t156318_ok : checkTreeNode 12 85 12 [3,5,11,1,0,7,10,9,0,2,4] [] [] t156318 = true := by
  decide +kernel
def t156317 : CertTree := (.dual 48 [(2,p 0x5cb4a05a4e252622394834518828c2),(1,p 0x2e5a5025271e31482c418820c2),(2,p 0x172d281e314824418820c2),(3,p 0x2d291a29481c318818c2),(1,p 0x294a)] [])
theorem t156317_ok : checkTreeNode 12 85 12 [3,5,0,1,0,7,10,9,0,2,4] [11] [] t156317 = true := by
  decide +kernel
def t156316 : CertTree := (.dual 7 [(1,p 0x1e39482c418820c2)] [])
theorem t156316_ok : checkTreeNode 12 85 12 [3,5,0,1,0,7,9,10,11,2,4] [] [] t156316 = true := by
  decide +kernel
def t156315 : CertTree := (.conflictDup 3 6 6 8)
theorem t156315_ok : checkTreeNode 12 85 12 [3,5,0,1,11,7,9,10,0,2,4] [] [] t156315 = true := by
  decide +kernel
def t156314 : CertTree := (.conflictDup 0 3 6 8)
theorem t156314_ok : checkTreeNode 12 85 12 [3,5,11,1,0,7,9,10,0,2,4] [] [] t156314 = true := by
  decide +kernel
def t156313 : CertTree := (.dual 48 [(2,p 0x5cb4a05a4e252622394834518828c2),(1,p 0x2e5a5025271e31482c418820c2),(2,p 0x172d281e314824418820c2),(3,p 0x2d291a29481c318818c2),(1,p 0x294a)] [])
theorem t156313_ok : checkTreeNode 12 85 12 [3,5,0,1,0,7,9,10,0,2,4] [11] [] t156313 = true := by
  decide +kernel
def t156312 : CertTree := (.branch false t185202 [(2,t185203),(4,t185204)])
theorem t156312_ok : checkTreeNode 12 85 12 [4,2,0,1,0,7,11,10,9,5,3] [] [] t156312 = true := by
  dsimp only [t156312, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t185202_ok,t185203_ok,t185204_ok]
  decide +kernel
def t156311 : CertTree := (.conflictDup 3 6 7 9)
theorem t156311_ok : checkTreeNode 12 85 12 [4,2,0,1,11,7,0,10,9,5,3] [] [] t156311 = true := by
  decide +kernel
def t156310 : CertTree := (.conflictDup 0 3 8 11)
theorem t156310_ok : checkTreeNode 12 85 12 [4,2,11,1,0,7,0,10,9,5,3] [] [] t156310 = true := by
  decide +kernel
def t156309 : CertTree := (.dual 48 [(2,p 0x1724e622394834518828c2),(1,p 0x1320e61e31482c418820c2),(2,p 0x1120e61e314824418820c2),(3,p 0x111ce61a29481c318818c2),(1,p 0x739c294a)] [])
theorem t156309_ok : checkTreeNode 12 85 12 [4,2,0,1,0,7,0,10,9,5,3] [11] [] t156309 = true := by
  decide +kernel
def t156308 : CertTree := (.conflictDup 5 7 8 11)
theorem t156308_ok : checkTreeNode 12 85 12 [4,2,0,1,0,7,11,9,10,5,3] [] [] t156308 = true := by
  decide +kernel
def t156307 : CertTree := (.conflictDup 4 6 8 11)
theorem t156307_ok : checkTreeNode 12 85 12 [4,2,0,1,11,7,0,9,10,5,3] [] [] t156307 = true := by
  decide +kernel
def t156306 : CertTree := (.conflictDup 0 4 8 11)
theorem t156306_ok : checkTreeNode 12 85 12 [4,2,11,1,0,7,0,9,10,5,3] [] [] t156306 = true := by
  decide +kernel
def t156305 : CertTree := (.dual 48 [(2,p 0x1724e622394834518828c2),(1,p 0x1320e61e31482c418820c2),(2,p 0x1120e61e314824418820c2),(3,p 0x111ce61a29481c318818c2),(1,p 0x739c294a)] [])
theorem t156305_ok : checkTreeNode 12 85 12 [4,2,0,1,0,7,0,9,10,5,3] [11] [] t156305 = true := by
  decide +kernel
def t156304 : CertTree := (.conflictDup 6 8 8 11)
theorem t156304_ok : checkTreeNode 12 85 12 [4,2,0,1,0,7,10,9,11,5,3] [] [] t156304 = true := by
  decide +kernel
def t156303 : CertTree := (.conflictDup 3 6 6 8)
theorem t156303_ok : checkTreeNode 12 85 12 [4,2,0,1,11,7,10,9,0,5,3] [] [] t156303 = true := by
  decide +kernel
def t156302 : CertTree := (.conflictDup 0 3 5 7)
theorem t156302_ok : checkTreeNode 12 85 12 [4,2,11,1,0,7,10,9,0,5,3] [] [] t156302 = true := by
  decide +kernel
def t156301 : CertTree := (.dual 48 [(2,p 0x5cb4a05a4e252622394834518828c2),(1,p 0x2e5a5025271e31482c418820c2),(2,p 0x172d281e314824418820c2),(3,p 0x2d291a29481c318818c2),(1,p 0x294a)] [])
theorem t156301_ok : checkTreeNode 12 85 12 [4,2,0,1,0,7,10,9,0,5,3] [11] [] t156301 = true := by
  decide +kernel
def t156300 : CertTree := (.branch false t185199 [(2,t185200),(4,t185201)])
theorem t156300_ok : checkTreeNode 12 85 12 [4,2,0,1,0,7,9,11,10,5,3] [] [] t156300 = true := by
  dsimp only [t156300, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t185199_ok,t185200_ok,t185201_ok]
  decide +kernel
def t156299 : CertTree := (.conflictDup 4 6 8 11)
theorem t156299_ok : checkTreeNode 12 85 12 [4,2,0,1,11,7,9,0,10,5,3] [] [] t156299 = true := by
  decide +kernel
def t156298 : CertTree := (.conflictDup 0 4 8 11)
theorem t156298_ok : checkTreeNode 12 85 12 [4,2,11,1,0,7,9,0,10,5,3] [] [] t156298 = true := by
  decide +kernel
def t156297 : CertTree := (.dual 48 [(2,p 0x2e5a0e250622394834518828c2),(1,p 0x2e4a0e21061e31482c418820c2),(2,p 0x2e420e21061e314824418820c2),(3,p 0x1121071a29481c318818c2),(1,p 0x8420294a)] [])
theorem t156297_ok : checkTreeNode 12 85 12 [4,2,0,1,0,7,9,0,10,5,3] [11] [] t156297 = true := by
  decide +kernel
def t156296 : CertTree := (.conflictDup 6 8 8 11)
theorem t156296_ok : checkTreeNode 12 85 12 [4,2,0,1,0,7,9,10,11,5,3] [] [] t156296 = true := by
  decide +kernel
def t156295 : CertTree := (.conflictDup 3 6 6 8)
theorem t156295_ok : checkTreeNode 12 85 12 [4,2,0,1,11,7,9,10,0,5,3] [] [] t156295 = true := by
  decide +kernel
def t156294 : CertTree := (.dual 48 [(2,p 0x2e5a502d271293111ca40c51852882942),(1,p 0x5cb4a04a4e3c62902946),(2,p 0x172d281e3148),(3,p 0x2d291a2948),(1,p 0x294a)] [])
theorem t156294_ok : checkTreeNode 12 85 12 [4,2,11,1,0,7,9,10,0,5,3] [] [] t156294 = true := by
  decide +kernel
def t156293 : CertTree := (.dual 48 [(2,p 0x5cb4a05a4e252622394834518828c2),(1,p 0x2e5a5025271e31482c418820c2),(2,p 0x172d281e314824418820c2),(3,p 0x2d291a29481c318818c2),(1,p 0x294a)] [])
theorem t156293_ok : checkTreeNode 12 85 12 [4,2,0,1,0,7,9,10,0,5,3] [11] [] t156293 = true := by
  decide +kernel
def t116377 : CertTree := (.dual 20 [(2,p 0x1520e61e39482c418820c2),(1,p 0x111ce61a314824418820c2),(1,p 0x1ce7162948)] [])
theorem t116377_ok : checkTreeNode 12 85 11 [3,5,0,1,0,7,0,10,9,2,4] [] [] t116377 = true := by
  decide +kernel
def t116376 : CertTree := (.advance 8 10 t156321)
theorem t116376_ok : checkTreeNode 12 85 11 [3,5,0,1,0,7,10,0,9,2,4] [] [] t116376 = true := by
  dsimp only [t116376, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t156321_ok]
  decide +kernel
def t116375 : CertTree := (.conflictDup 3 5 8 10)
theorem t116375_ok : checkTreeNode 12 85 11 [3,5,0,1,10,7,0,0,9,2,4] [] [] t116375 = true := by
  decide +kernel
def t116374 : CertTree := (.conflictDup 1 3 8 11)
theorem t116374_ok : checkTreeNode 12 85 11 [3,5,10,1,0,7,0,0,9,2,4] [] [] t116374 = true := by
  decide +kernel
def t116373 : CertTree := (.dual 48 [(2,p 0x5d724e622394834518828c2),(1,p 0x5d320e61e31482c418820c2),(2,p 0x5d120e61e314824418820c2),(3,p 0x4511ce61a29481c318818c2),(1,p 0x44739c294a)] [])
theorem t116373_ok : checkTreeNode 12 85 11 [3,5,0,1,0,7,0,0,9,2,4] [10] [] t116373 = true := by
  decide +kernel
def t116372 : CertTree := (.dual 20 [(2,p 0x1520e61e39482c418820c2),(1,p 0x111ce61a314824418820c2),(1,p 0x1ce7162948)] [])
theorem t116372_ok : checkTreeNode 12 85 11 [3,5,0,1,0,7,0,9,10,2,4] [] [] t116372 = true := by
  decide +kernel
def t116371 : CertTree := (.branch false t156317 [(2,t156318),(4,t156319),(8,t156320)])
theorem t116371_ok : checkTreeNode 12 85 11 [3,5,0,1,0,7,10,9,0,2,4] [] [] t116371 = true := by
  dsimp only [t116371, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t156317_ok,t156318_ok,t156319_ok,t156320_ok]
  decide +kernel
def t116370 : CertTree := (.dual 10003 [(1429,p 0x5cb4a0890730739439c82c418820c2),(1428,p 0x94a439ce)] [])
theorem t116370_ok : checkTreeNode 12 85 11 [3,5,0,1,10,7,0,9,0,2,4] [] [] t116370 = true := by
  decide +kernel
def t116369 : CertTree := (.dual 48 [(2,p 0x5cb4a0b9273111ca40c51852882942),(1,p 0x172d282641cc3c62902946),(2,p 0xb96941120e61e3148),(3,p 0x1694911ce61a2948),(1,p 0x739c294a)] [])
theorem t116369_ok : checkTreeNode 12 85 11 [3,5,10,1,0,7,0,9,0,2,4] [] [] t116369 = true := by
  decide +kernel
def t116368 : CertTree := (.dual 48 [(2,p 0xb96941724e622394834518828c2),(1,p 0xb96941320e61e31482c418820c2),(2,p 0xb96941120e61e314824418820c2),(3,p 0x1694911ce61a29481c318818c2),(1,p 0x739c294a)] [])
theorem t116368_ok : checkTreeNode 12 85 11 [3,5,0,1,0,7,0,9,0,2,4] [10] [] t116368 = true := by
  decide +kernel
def t116367 : CertTree := (.conflictDup 5 7 8 11)
theorem t116367_ok : checkTreeNode 12 85 11 [3,5,0,1,0,7,9,0,10,2,4] [] [] t116367 = true := by
  decide +kernel
def t116366 : CertTree := (.branch false t156313 [(2,t156314),(4,t156315),(8,t156316)])
theorem t116366_ok : checkTreeNode 12 85 11 [3,5,0,1,0,7,9,10,0,2,4] [] [] t116366 = true := by
  dsimp only [t116366, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t156313_ok,t156314_ok,t156315_ok,t156316_ok]
  decide +kernel
def t116365 : CertTree := (.dual 10003 [(1429,p 0x175c841c420c2c418820c2),(1428,p 0x264210)] [])
theorem t116365_ok : checkTreeNode 12 85 11 [3,5,0,1,10,7,9,0,0,2,4] [] [] t116365 = true := by
  decide +kernel
def t116364 : CertTree := (.conflictDup 1 4 5 7)
theorem t116364_ok : checkTreeNode 12 85 11 [3,5,10,1,0,7,9,0,0,2,4] [] [] t116364 = true := by
  decide +kernel
def t116363 : CertTree := (.dual 48 [(2,p 0xbae5a0e250622394834518828c2),(1,p 0xbae4a0e21061e31482c418820c2),(2,p 0xbae420e21061e314824418820c2),(3,p 0x5d121071a29481c318818c2),(1,p 0x8420294a)] [])
theorem t116363_ok : checkTreeNode 12 85 11 [3,5,0,1,0,7,9,0,0,2,4] [10] [] t116363 = true := by
  decide +kernel
def t116362 : CertTree := (.branch false t156309 [(2,t156310),(4,t156311),(6,t156312)])
theorem t116362_ok : checkTreeNode 12 85 11 [4,2,0,1,0,7,0,10,9,5,3] [] [] t116362 = true := by
  dsimp only [t116362, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t156309_ok,t156310_ok,t156311_ok,t156312_ok]
  decide +kernel
def t116361 : CertTree := (.conflictDup 5 7 8 11)
theorem t116361_ok : checkTreeNode 12 85 11 [4,2,0,1,0,7,10,0,9,5,3] [] [] t116361 = true := by
  decide +kernel
def t116360 : CertTree := (.conflictDup 4 6 8 11)
theorem t116360_ok : checkTreeNode 12 85 11 [4,2,0,1,10,7,0,0,9,5,3] [] [] t116360 = true := by
  decide +kernel
def t116359 : CertTree := (.conflictDup 0 4 8 11)
theorem t116359_ok : checkTreeNode 12 85 11 [4,2,10,1,0,7,0,0,9,5,3] [] [] t116359 = true := by
  decide +kernel
def t116358 : CertTree := (.dual 48 [(2,p 0x5d724e622394834518828c2),(1,p 0x5d320e61e31482c418820c2),(2,p 0x5d120e61e314824418820c2),(3,p 0x4511ce61a29481c318818c2),(1,p 0x44739c294a)] [])
theorem t116358_ok : checkTreeNode 12 85 11 [4,2,0,1,0,7,0,0,9,5,3] [10] [] t116358 = true := by
  decide +kernel
def t116357 : CertTree := (.branch false t156305 [(2,t156306),(4,t156307),(6,t156308)])
theorem t116357_ok : checkTreeNode 12 85 11 [4,2,0,1,0,7,0,9,10,5,3] [] [] t116357 = true := by
  dsimp only [t116357, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t156305_ok,t156306_ok,t156307_ok,t156308_ok]
  decide +kernel
def t116356 : CertTree := (.branch false t156301 [(2,t156302),(4,t156303),(8,t156304)])
theorem t116356_ok : checkTreeNode 12 85 11 [4,2,0,1,0,7,10,9,0,5,3] [] [] t116356 = true := by
  dsimp only [t116356, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t156301_ok,t156302_ok,t156303_ok,t156304_ok]
  decide +kernel
def t116355 : CertTree := (.dual 10001 [(526,p 0x5cb4a0b94730839441c834618830c2),(527,p 0x5cb4a0890730739439c82c418820c2),(1052,p 0x4a52)] [])
theorem t116355_ok : checkTreeNode 12 85 11 [4,2,0,1,10,7,0,9,0,5,3] [] [] t116355 = true := by
  decide +kernel
def t116354 : CertTree := (.dual 48 [(2,p 0x5cb4a0b9273111ca40c51852882942),(1,p 0x172d282641cc3c62902946),(2,p 0xb96941120e61e3148),(3,p 0x1694911ce61a2948),(1,p 0x739c294a)] [])
theorem t116354_ok : checkTreeNode 12 85 11 [4,2,10,1,0,7,0,9,0,5,3] [] [] t116354 = true := by
  decide +kernel
def t116353 : CertTree := (.dual 48 [(2,p 0xb96941724e622394834518828c2),(1,p 0xb96941320e61e31482c418820c2),(2,p 0xb96941120e61e314824418820c2),(3,p 0x1694911ce61a29481c318818c2),(1,p 0x739c294a)] [])
theorem t116353_ok : checkTreeNode 12 85 11 [4,2,0,1,0,7,0,9,0,5,3] [10] [] t116353 = true := by
  decide +kernel
def t116352 : CertTree := (.branch false t156297 [(2,t156298),(4,t156299),(7,t156300)])
theorem t116352_ok : checkTreeNode 12 85 11 [4,2,0,1,0,7,9,0,10,5,3] [] [] t116352 = true := by
  dsimp only [t116352, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t156297_ok,t156298_ok,t156299_ok,t156300_ok]
  decide +kernel
def t116351 : CertTree := (.branch false t156293 [(2,t156294),(4,t156295),(8,t156296)])
theorem t116351_ok : checkTreeNode 12 85 11 [4,2,0,1,0,7,9,10,0,5,3] [] [] t116351 = true := by
  dsimp only [t116351, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t156293_ok,t156294_ok,t156295_ok,t156296_ok]
  decide +kernel
def t116350 : CertTree := (.dual 8 [(1,p 0x175c941c420c2c518820c2),(1,p 0x264210)] [])
theorem t116350_ok : checkTreeNode 12 85 11 [4,2,0,1,10,7,9,0,0,5,3] [] [] t116350 = true := by
  decide +kernel
def t116349 : CertTree := (.conflictDup 0 3 5 7)
theorem t116349_ok : checkTreeNode 12 85 11 [4,2,10,1,0,7,9,0,0,5,3] [] [] t116349 = true := by
  decide +kernel
def t116348 : CertTree := (.dual 48 [(2,p 0xbae5a0e250622394834518828c2),(1,p 0xbae4a0e21061e31482c418820c2),(2,p 0xbae420e21061e314824418820c2),(3,p 0x5d121071a29481c318818c2),(1,p 0x8420294a)] [])
theorem t116348_ok : checkTreeNode 12 85 11 [4,2,0,1,0,7,9,0,0,5,3] [10] [] t116348 = true := by
  decide +kernel
def t77239 : CertTree := (.branch false t116373 [(2,t116374),(4,t116375),(6,t116376),(7,t116377)])
theorem t77239_ok : checkTreeNode 12 85 10 [3,5,0,1,0,7,0,0,9,2,4] [] [] t77239 = true := by
  dsimp only [t77239, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t116373_ok,t116374_ok,t116375_ok,t116376_ok,t116377_ok]
  decide +kernel
def t77238 : CertTree := (.branch false t116368 [(2,t116369),(4,t116370),(6,t116371),(8,t116372)])
theorem t77238_ok : checkTreeNode 12 85 10 [3,5,0,1,0,7,0,9,0,2,4] [] [] t77238 = true := by
  dsimp only [t77238, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t116368_ok,t116369_ok,t116370_ok,t116371_ok,t116372_ok]
  decide +kernel
def t77237 : CertTree := (.branch false t116363 [(2,t116364),(4,t116365),(7,t116366),(8,t116367)])
theorem t77237_ok : checkTreeNode 12 85 10 [3,5,0,1,0,7,9,0,0,2,4] [] [] t77237 = true := by
  dsimp only [t77237, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t116363_ok,t116364_ok,t116365_ok,t116366_ok,t116367_ok]
  decide +kernel
def t77236 : CertTree := (.dual 9998 [(476,p 0xbaeb94730839441c834618830c2),(476,p 0xbae890730739439c834518820c2),(953,p 0xaa239ce)] [])
theorem t77236_ok : checkTreeNode 12 85 10 [3,5,0,1,9,7,0,0,0,2,4] [] [] t77236 = true := by
  decide +kernel
def t77235 : CertTree := (.dual 48 [(2,p 0xbaeb9273111ca40c51852882942),(1,p 0x2eba641cc3c62902946),(2,p 0x175d120e61e3148),(3,p 0x174511ce61a2948),(1,p 0x44739c294a)] [])
theorem t77235_ok : checkTreeNode 12 85 10 [3,5,9,1,0,7,0,0,0,2,4] [] [] t77235 = true := by
  decide +kernel
def t77234 : CertTree := (.dual 48 [(2,p 0x175d724e622394834518828c2),(1,p 0x175d320e61e31482c418820c2),(2,p 0x175d120e61e314824418820c2),(3,p 0x174511ce61a29481c318818c2),(1,p 0x44739c294a)] [])
theorem t77234_ok : checkTreeNode 12 85 10 [3,5,0,1,0,7,0,0,0,2,4] [9] [] t77234 = true := by
  decide +kernel
def t77233 : CertTree := (.branch false t116358 [(2,t116359),(4,t116360),(6,t116361),(7,t116362)])
theorem t77233_ok : checkTreeNode 12 85 10 [4,2,0,1,0,7,0,0,9,5,3] [] [] t77233 = true := by
  dsimp only [t77233, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t116358_ok,t116359_ok,t116360_ok,t116361_ok,t116362_ok]
  decide +kernel
def t77232 : CertTree := (.branch false t116353 [(2,t116354),(4,t116355),(6,t116356),(8,t116357)])
theorem t77232_ok : checkTreeNode 12 85 10 [4,2,0,1,0,7,0,9,0,5,3] [] [] t77232 = true := by
  dsimp only [t77232, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t116353_ok,t116354_ok,t116355_ok,t116356_ok,t116357_ok]
  decide +kernel
def t77231 : CertTree := (.branch false t116348 [(2,t116349),(4,t116350),(7,t116351),(8,t116352)])
theorem t77231_ok : checkTreeNode 12 85 10 [4,2,0,1,0,7,9,0,0,5,3] [] [] t77231 = true := by
  dsimp only [t77231, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t116348_ok,t116349_ok,t116350_ok,t116351_ok,t116352_ok]
  decide +kernel
def t77230 : CertTree := (.dual 9998 [(476,p 0xbaeb94730839441c834618830c2),(476,p 0xbae890730739439c834518820c2),(953,p 0xaa239ce)] [])
theorem t77230_ok : checkTreeNode 12 85 10 [4,2,0,1,9,7,0,0,0,5,3] [] [] t77230 = true := by
  decide +kernel
def t77229 : CertTree := (.dual 48 [(2,p 0xbaeb9273111ca40c51852882942),(1,p 0x2eba641cc3c62902946),(2,p 0x175d120e61e3148),(3,p 0x174511ce61a2948),(1,p 0x44739c294a)] [])
theorem t77229_ok : checkTreeNode 12 85 10 [4,2,9,1,0,7,0,0,0,5,3] [] [] t77229 = true := by
  decide +kernel
def t77228 : CertTree := (.dual 48 [(2,p 0x175d724e622394834518828c2),(1,p 0x175d320e61e31482c418820c2),(2,p 0x175d120e61e314824418820c2),(3,p 0x174511ce61a29481c318818c2),(1,p 0x44739c294a)] [])
theorem t77228_ok : checkTreeNode 12 85 10 [4,2,0,1,0,7,0,0,0,5,3] [9] [] t77228 = true := by
  decide +kernel
def t41798 : CertTree := (.branch false t77234 [(2,t77235),(4,t77236),(6,t77237),(7,t77238),(8,t77239)])
theorem t41798_ok : checkTreeNode 12 85 9 [3,5,0,1,0,7,0,0,0,2,4] [] [] t41798 = true := by
  dsimp only [t41798, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t77234_ok,t77235_ok,t77236_ok,t77237_ok,t77238_ok,t77239_ok]
  decide +kernel
def t41797 : CertTree := (.branch false t77228 [(2,t77229),(4,t77230),(6,t77231),(7,t77232),(8,t77233)])
theorem t41797_ok : checkTreeNode 12 85 9 [4,2,0,1,0,7,0,0,0,5,3] [] [] t41797 = true := by
  dsimp only [t41797, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t77228_ok,t77229_ok,t77230_ok,t77231_ok,t77232_ok,t77233_ok]
  decide +kernel
def t20709 : CertTree := (.dual 10002 [(1667,p 0xba679e314824418820c2),(833,p 0x1e6962948),(833,p 0x1e318c)] [])
theorem t20709_ok : checkTreeNode 12 85 8 [3,5,0,1,0,0,0,0,7,2,4] [] [] t20709 = true := by
  decide +kernel
def t20708 : CertTree := (.dual 8 [(1,p 0x172d282a89e39482c518820c2),(1,p 0x318c)] [])
theorem t20708_ok : checkTreeNode 12 85 8 [3,5,0,1,0,0,0,7,0,2,4] [] [] t20708 = true := by
  decide +kernel
def t20707 : CertTree := (.dual 8 [(1,p 0x175ca41c89e39482c518820c2),(1,p 0x318c)] [])
theorem t20707_ok : checkTreeNode 12 85 8 [3,5,0,1,0,0,7,0,0,2,4] [] [] t20707 = true := by
  decide +kernel
def t20706 : CertTree := (.advance 0 2 t41798)
theorem t20706_ok : checkTreeNode 12 85 8 [3,5,0,1,0,7,0,0,0,2,4] [] [] t20706 = true := by
  dsimp only [t20706, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t41798_ok]
  decide +kernel
def t20705 : CertTree := (.conflictDup 0 2 3 5)
theorem t20705_ok : checkTreeNode 12 85 8 [3,5,0,1,7,0,0,0,0,2,4] [] [] t20705 = true := by
  decide +kernel
def t20704 : CertTree := (.conflictDup 0 2 2 4)
theorem t20704_ok : checkTreeNode 12 85 8 [3,5,7,1,0,0,0,0,0,2,4] [] [] t20704 = true := by
  decide +kernel
def t20703 : CertTree := (.dual 48 [(2,p 0x2ebae9a2394834518828c2),(1,p 0x2eba689e31482c418820c2),(2,p 0x2eba289e314824418820c2),(3,p 0x2e8a279a29481c318818c2),(1,p 0x2279a294a)] [])
theorem t20703_ok : checkTreeNode 12 85 8 [3,5,0,1,0,0,0,0,0,2,4] [7] [] t20703 = true := by
  decide +kernel
def t20702 : CertTree := (.dual 8 [(1,p 0xbaa89e39482c518820c2),(1,p 0x318c)] [])
theorem t20702_ok : checkTreeNode 12 85 8 [4,2,0,1,0,0,0,0,7,5,3] [] [] t20702 = true := by
  decide +kernel
def t20701 : CertTree := (.dual 8 [(1,p 0x172d282a89e39482c518820c2),(1,p 0x318c)] [])
theorem t20701_ok : checkTreeNode 12 85 8 [4,2,0,1,0,0,0,7,0,5,3] [] [] t20701 = true := by
  decide +kernel
def t20700 : CertTree := (.dual 8 [(1,p 0x175ca41c89e39482c518820c2),(1,p 0x318c)] [])
theorem t20700_ok : checkTreeNode 12 85 8 [4,2,0,1,0,0,7,0,0,5,3] [] [] t20700 = true := by
  decide +kernel
def t20699 : CertTree := (.advance 9 11 t41797)
theorem t20699_ok : checkTreeNode 12 85 8 [4,2,0,1,0,7,0,0,0,5,3] [] [] t20699 = true := by
  dsimp only [t20699, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t41797_ok]
  decide +kernel
def t20698 : CertTree := (.conflictDup 3 5 9 11)
theorem t20698_ok : checkTreeNode 12 85 8 [4,2,0,1,7,0,0,0,0,5,3] [] [] t20698 = true := by
  decide +kernel
def t20697 : CertTree := (.conflictDup 2 4 9 11)
theorem t20697_ok : checkTreeNode 12 85 8 [4,2,7,1,0,0,0,0,0,5,3] [] [] t20697 = true := by
  decide +kernel
def t20696 : CertTree := (.dual 48 [(2,p 0x2ebae9a2394834518828c2),(1,p 0x2eba689e31482c418820c2),(2,p 0x2eba289e314824418820c2),(3,p 0x2e8a279a29481c318818c2),(1,p 0x2279a294a)] [])
theorem t20696_ok : checkTreeNode 12 85 8 [4,2,0,1,0,0,0,0,0,5,3] [7] [] t20696 = true := by
  decide +kernel
def t9668 : CertTree := (.branch false t20703 [(2,t20704),(4,t20705),(5,t20706),(6,t20707),(7,t20708),(8,t20709)])
theorem t9668_ok : checkTreeNode 12 85 7 [3,5,0,1,0,0,0,0,0,2,4] [] [] t9668 = true := by
  dsimp only [t9668, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t20703_ok,t20704_ok,t20705_ok,t20706_ok,t20707_ok,t20708_ok,t20709_ok]
  decide +kernel
def t9667 : CertTree := (.branch false t20696 [(2,t20697),(4,t20698),(5,t20699),(6,t20700),(7,t20701),(8,t20702)])
theorem t9667_ok : checkTreeNode 12 85 7 [4,2,0,1,0,0,0,0,0,5,3] [] [] t9667 = true := by
  dsimp only [t9667, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t20696_ok,t20697_ok,t20698_ok,t20699_ok,t20700_ok,t20701_ok,t20702_ok]
  decide +kernel
def t3864 : CertTree := (.dual 10000 [(278,p 0x175513c72905922082),(833,p 0x174d13c62905922082),(139,p 0x153cf34629048a1082),(972,p 0x113cf2c529048a1082),(556,p 0x113cd14a50a1082)] [])
theorem t3864_ok : checkTreeNode 12 85 6 [3,0,0,1,0,0,0,0,5,2,4] [] [] t3864 = true := by
  decide +kernel
def t3863 : CertTree := (.dual 9997 [(588,p 0x2e5a505d34482906962882),(588,p 0x2e5a504d13462905922082),(589,p 0x18c60a1082)] [])
theorem t3863_ok : checkTreeNode 12 85 6 [3,0,0,1,0,0,0,5,0,2,4] [] [] t3863 = true := by
  decide +kernel
def t3862 : CertTree := (.dual 10001 [(417,p 0x2eb9483913c72906962882),(833,p 0x2eb9483913c72905922082),(833,p 0x63181084)] [])
theorem t3862_ok : checkTreeNode 12 85 6 [3,0,0,1,0,0,5,0,0,2,4] [] [] t3862 = true := by
  decide +kernel
def t3861 : CertTree := (.dual 10003 [(714,p 0x2ebaa41cc3c72905922082),(715,p 0x2eba241cc3c72905922082),(1428,p 0x1084)] [])
theorem t3861_ok : checkTreeNode 12 85 6 [3,0,0,1,0,5,0,0,0,2,4] [] [] t3861 = true := by
  decide +kernel
def t3860 : CertTree := (.conflictDup 3 5 9 11)
theorem t3860_ok : checkTreeNode 12 85 6 [3,0,0,1,5,0,0,0,0,2,4] [] [] t3860 = true := by
  decide +kernel
def t3859 : CertTree := (.conflictDup 2 4 9 11)
theorem t3859_ok : checkTreeNode 12 85 6 [3,0,5,1,0,0,0,0,0,2,4] [] [] t3859 = true := by
  decide +kernel
def t3858 : CertTree := (.advance 9 11 t9668)
theorem t3858_ok : checkTreeNode 12 85 6 [3,5,0,1,0,0,0,0,0,2,4] [] [] t3858 = true := by
  dsimp only [t3858, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t9668_ok]
  decide +kernel
def t3857 : CertTree := (.dual 48 [(2,p 0x5d75d34472906962882),(1,p 0x5d74d13c62905922082),(2,p 0x5d74513c62904922082),(3,p 0x5d144f34529038e1882),(1,p 0x113cd14a50a1082)] [])
theorem t3857_ok : checkTreeNode 12 85 6 [3,0,0,1,0,0,0,0,0,2,4] [5] [] t3857 = true := by
  decide +kernel
def t3856 : CertTree := (.advance 0 2 t9667)
theorem t3856_ok : checkTreeNode 12 85 6 [4,2,0,1,0,0,0,0,0,5,3] [] [] t3856 = true := by
  dsimp only [t3856, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t9667_ok]
  decide +kernel
def t3855 : CertTree := (.dual 8 [(1,p 0x5cb524baa89e39482c518820c2),(1,p 0xa528318c)] [])
theorem t3855_ok : checkTreeNode 12 85 6 [4,2,0,1,0,0,0,0,5,0,3] [] [] t3855 = true := by
  decide +kernel
def t3854 : CertTree := (.dual 8 [(1,p 0x5d72d282a89e39482c518820c2),(1,p 0xa528318c)] [])
theorem t3854_ok : checkTreeNode 12 85 6 [4,2,0,1,0,0,0,5,0,0,3] [] [] t3854 = true := by
  decide +kernel
def t3853 : CertTree := (.dual 8 [(1,p 0x5d75ca41c89e39482c518820c2),(1,p 0xa528318c)] [])
theorem t3853_ok : checkTreeNode 12 85 6 [4,2,0,1,0,0,5,0,0,0,3] [] [] t3853 = true := by
  decide +kernel
def t3852 : CertTree := (.dual 10003 [(714,p 0x5d75d320e61e39482c518820c2),(715,p 0x5d75d320e61e394824418820c2),(1428,p 0x5294)] [])
theorem t3852_ok : checkTreeNode 12 85 6 [4,2,0,1,0,5,0,0,0,0,3] [] [] t3852 = true := by
  decide +kernel
def t3851 : CertTree := (.conflictDup 0 2 3 5)
theorem t3851_ok : checkTreeNode 12 85 6 [4,2,0,1,5,0,0,0,0,0,3] [] [] t3851 = true := by
  decide +kernel
def t3850 : CertTree := (.conflictDup 0 2 2 4)
theorem t3850_ok : checkTreeNode 12 85 6 [4,2,5,1,0,0,0,0,0,0,3] [] [] t3850 = true := by
  decide +kernel
def t3849 : CertTree := (.dual 48 [(2,p 0xbaebae9a2394834518828c2),(1,p 0xbaeba689e31482c418820c2),(2,p 0xbaeba289e314824418820c2),(3,p 0xbae8a279a29481c318818c2),(1,p 0x2d4a2279a294a)] [])
theorem t3849_ok : checkTreeNode 12 85 6 [4,2,0,1,0,0,0,0,0,0,3] [5] [] t3849 = true := by
  decide +kernel
def t1258 : CertTree := (.branch false t3857 [(1,t3858),(2,t3859),(4,t3860),(5,t3861),(6,t3862),(7,t3863),(8,t3864)])
theorem t1258_ok : checkTreeNode 12 85 5 [3,0,0,1,0,0,0,0,0,2,4] [] [] t1258 = true := by
  dsimp only [t1258, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t3857_ok,t3858_ok,t3859_ok,t3860_ok,t3861_ok,t3862_ok,t3863_ok,t3864_ok]
  decide +kernel
def t1257 : CertTree := (.dual 10002 [(682,p 0x172d6a16b4975513c72905922082),(454,p 0x172d6a16b4974cf3c72905922082),(228,p 0x172d6a16b49744f3462905922082),(227,p 0x172d6a16b4953cf34629048a1082),(682,p 0xb96b50f18c60a1082)] [])
theorem t1257_ok : checkTreeNode 12 85 5 [3,0,0,1,0,0,0,0,4,2,0] [] [] t1257 = true := by
  decide +kernel
def t1256 : CertTree := (.dual 9998 [(588,p 0x172d6a2e5a505d34482906962882),(588,p 0x172d6a2e5a504d13462905922082),(589,p 0x2e5ad418c60a1082),(294,p 0x2d6b0a1082)] [])
theorem t1256_ok : checkTreeNode 12 85 5 [3,0,0,1,0,0,0,4,0,2,0] [] [] t1256 = true := by
  decide +kernel
def t1255 : CertTree := (.dual 10003 [(1429,p 0x172d6a2ea9483913c72905922082),(714,p 0x2d6b0a1082)] [])
theorem t1255_ok : checkTreeNode 12 85 5 [3,0,0,1,0,0,4,0,0,2,0] [] [] t1255 = true := by
  decide +kernel
def t1254 : CertTree := (.dual 10003 [(1429,p 0x172d6a2eba641cc3c72905922082),(1428,p 0xb5ac1084)] [])
theorem t1254_ok : checkTreeNode 12 85 5 [3,0,0,1,0,4,0,0,0,2,0] [] [] t1254 = true := by
  decide +kernel
def t1253 : CertTree := (.dual 10002 [(531,p 0x172d6a2ebae99062873106962882),(439,p 0x172d6a2eba688e62873106962882),(151,p 0x172d6a2ea9e68c628631048a1082),(19,p 0x5cb5a8ba679a318a18c40a1082),(15,p 0x5cb5a8aa679a318a18c40a1082),(19,p 0x5cb5a8aa279a318a18c40a1082),(351,p 0xb96b51544f18c60a1082),(195,p 0x2e5ad444f18c60a1082),(20,p 0xb96b50f18c60a1082),(317,p 0x2e5ad41ce70a1082),(34,p 0x172d6a0a1082)] [])
theorem t1253_ok : checkTreeNode 12 85 5 [3,0,0,1,4,0,0,0,0,2,0] [] [] t1253 = true := by
  decide +kernel
def t1252 : CertTree := (.dual 48 [(2,p 0x172d6a2ebae9a2394818a3162882),(1,p 0x172d6a2eba689e314814a3122082),(2,p 0xb96b5175d144f18a4122082),(3,p 0xb96b5174513cd14a40e1882),(1,p 0xb96b5113cd14a50a1082),(15,p 0x5ad6)] [])
theorem t1252_ok : checkTreeNode 12 85 5 [3,0,4,1,0,0,0,0,0,2,0] [] [] t1252 = true := by
  decide +kernel
def t1251 : CertTree := (.dual 10003 [(1429,p 0x172d6a2eba689e39482c418820c2),(1428,p 0x5ad6)] [])
theorem t1251_ok : checkTreeNode 12 85 5 [3,4,0,1,0,0,0,0,0,2,0] [] [] t1251 = true := by
  decide +kernel
def t1250 : CertTree := (.dual 48 [(2,p 0x2e5ad45d75d34472906962882),(1,p 0x2e5ad45d74d13c62905922082),(2,p 0x2e5ad45d74513c62904922082),(3,p 0x2e5ad45d144f34529038e1882),(1,p 0xb96b5113cd14a50a1082),(15,p 0x5ad6)] [])
theorem t1250_ok : checkTreeNode 12 85 5 [3,0,0,1,0,0,0,0,0,2,0] [4] [] t1250 = true := by
  decide +kernel
def t1249 : CertTree := (.dual 10003 [(714,p 0x5d75513c72905883109),(715,p 0x5d74513c72905883109),(1428,p 0x3)] [])
theorem t1249_ok : checkTreeNode 12 85 5 [0,2,0,1,0,0,0,0,0,4,3] [] [] t1249 = true := by
  decide +kernel
def t1248 : CertTree := (.dual 10003 [(714,p 0xb96a4974d13c72905883109),(715,p 0xb96a4974d13c62905883109),(357,p 0x5cb52479e58a5205),(714,p 0x3)] [])
theorem t1248_ok : checkTreeNode 12 85 5 [0,2,0,1,0,0,0,0,4,0,3] [] [] t1248 = true := by
  decide +kernel
def t1247 : CertTree := (.dual 10000 [(606,p 0xbae5a505d344829068a310b),(303,p 0xbae5a504d13462905883109),(303,p 0xbae5a504513462904883109),(303,p 0x2d4a0c6305),(455,p 0x16a503)] [])
theorem t1247_ok : checkTreeNode 12 85 5 [0,2,0,1,0,0,0,4,0,0,3] [] [] t1247 = true := by
  decide +kernel
def t1246 : CertTree := (.dual 10003 [(476,p 0xbaeb9683913c72905883109),(953,p 0xbaea9283913c72905883109),(1428,p 0x14a503)] [])
theorem t1246_ok : checkTreeNode 12 85 5 [0,2,0,1,0,0,4,0,0,0,3] [] [] t1246 = true := by
  decide +kernel
def t1245 : CertTree := (.dual 10002 [(278,p 0xbaebae59cc44829068c310d),(555,p 0xbaeba241cc3c72904883109),(556,p 0xbaeaa241cc3c62904883109),(1111,p 0x14a505)] [])
theorem t1245_ok : checkTreeNode 12 85 5 [0,2,0,1,0,4,0,0,0,0,3] [] [] t1245 = true := by
  decide +kernel
def t1244 : CertTree := (.dual 9999 [(217,p 0xbaebae990628831068c310d),(218,p 0xbaebae990628731068a310b),(579,p 0xbaebaa78e628731058a310b),(145,p 0x175d33cd18c50c6205),(145,p 0x175d13cd18c50c6205),(508,p 0x2d4a2278c6305),(145,p 0xb52878c6305)] [])
theorem t1244_ok : checkTreeNode 12 85 5 [0,2,0,1,4,0,0,0,0,0,3] [] [] t1244 = true := by
  decide +kernel
def t1243 : CertTree := (.dual 48 [(2,p 0xbaebae9a2394818a30a510b),(1,p 0x5d75d344f18a40a5189),(2,p 0x2ebae8a278c5209),(3,p 0x2eba289e68a5207),(1,p 0xb52889e68a5285),(15,p 0x3)] [])
theorem t1243_ok : checkTreeNode 12 85 5 [0,2,4,1,0,0,0,0,0,0,3] [] [] t1243 = true := by
  decide +kernel
def t1242 : CertTree := (.branch false t3849 [(2,t3850),(4,t3851),(5,t3852),(6,t3853),(7,t3854),(8,t3855),(9,t3856)])
theorem t1242_ok : checkTreeNode 12 85 5 [4,2,0,1,0,0,0,0,0,0,3] [] [] t1242 = true := by
  dsimp only [t1242, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t3849_ok,t3850_ok,t3851_ok,t3852_ok,t3853_ok,t3854_ok,t3855_ok,t3856_ok]
  decide +kernel
def t1241 : CertTree := (.dual 48 [(2,p 0x175d75d344729068a310b),(1,p 0x175d74d13c62905883109),(2,p 0x175d74513c62904883109),(3,p 0x175d144f3452903863107),(1,p 0xb52889e68a5285),(15,p 0x3)] [])
theorem t1241_ok : checkTreeNode 12 85 5 [0,2,0,1,0,0,0,0,0,0,3] [4] [] t1241 = true := by
  decide +kernel
def t300 : CertTree := (.dual 10003 [(714,p 0xbaeaa278e520b249),(715,p 0xbae8a278e520b249),(1428,p 0x143)] [])
theorem t300_ok : checkTreeNode 12 85 4 [0,0,0,1,0,0,0,0,0,2,3] [] [] t300 = true := by
  decide +kernel
def t299 : CertTree := (.dual 10000 [(222,p 0x2e5ad42d692eba688e520d2cb),(111,p 0x2e5ad42d692e9a278e520b249),(889,p 0x2e5ad42d692e9a278c520b249),(111,p 0x2e5ad42d692a99e78c520b249),(389,p 0x2e5ad42d691e7962948145),(111,p 0x2d6b1e318c145),(223,p 0xb5ac318c145),(3000,p 0x16b583)] [])
theorem t299_ok : checkTreeNode 12 85 4 [0,0,0,1,0,0,0,0,3,2,0] [] [] t299 = true := by
  decide +kernel
def t298 : CertTree := (.dual 9999 [(333,p 0x2e5ad45cb4a0ba688e520d2cb),(667,p 0x2e5ad45cb4a09a278c520b249),(333,p 0x2e5ad45cb4a08a278c5209249),(667,p 0x5cb5a879a294a145),(3000,p 0x16b583)] [])
theorem t298_ok : checkTreeNode 12 85 4 [0,0,0,1,0,0,0,3,0,2,0] [] [] t298 = true := by
  decide +kernel
def t297 : CertTree := (.dual 10002 [(213,p 0x2e5ad45d72d072678e520b2cb),(425,p 0x2e5ad45d72d072278e520b2cb),(213,p 0x2e5ad45d72d072278e520b2c9),(426,p 0x2e5ad45d325072278e5209249),(425,p 0x5cb5a8398c145),(3404,p 0x16b583)] [])
theorem t297_ok : checkTreeNode 12 85 4 [0,0,0,1,0,0,3,0,0,2,0] [] [] t297 = true := by
  decide +kernel
def t296 : CertTree := (.dual 10000 [(306,p 0x2e5ad45d75cb398890520f34d),(102,p 0x2e5ad45d74c839878e520d2c9),(816,p 0x2e5ad45d744839878c5209249),(103,p 0x2e5ad45d13c739868c5209145),(408,p 0xb96b5094a439ce145),(153,p 0x5ad6145),(3163,p 0x16b583)] [])
theorem t296_ok : checkTreeNode 12 85 4 [0,0,0,1,0,3,0,0,0,2,0] [] [] t296 = true := by
  decide +kernel
def t295 : CertTree := (.dual 10003 [(81,p 0x2e5ad45d75d320c50e620d34d),(651,p 0x2e5ad45d75d320c50e620d2cb),(81,p 0x2e5ad45d74d11cc50e620d2cb),(163,p 0x2e5ad45d74d11cc50c620b249),(81,p 0x2e5ad45d53cf1cc50c620b249),(163,p 0x172d6a16948f3463143188145),(4552,p 0x16b583)] [])
theorem t295_ok : checkTreeNode 12 85 4 [0,0,0,1,3,0,0,0,0,2,0] [] [] t295 = true := by
  decide +kernel
def t294 : CertTree := (.dual 48 [(2,p 0x2e5ad45d75d344729031462cb),(1,p 0x2e5ad45d74d13c62902946249),(2,p 0x172d6a2eba289e3148249),(3,p 0x172d6a2e8a279a29481c7),(1,p 0x172d6a2279a294a145),(15,p 0x16b583)] [])
theorem t294_ok : checkTreeNode 12 85 4 [0,0,3,1,0,0,0,0,0,2,0] [] [] t294 = true := by
  decide +kernel
def t293 : CertTree := (.dual 8 [(1,p 0x2e5ad45d75513c729058a3109),(1,p 0x172d6a0c6305),(2,p 0x16b583)] [])
theorem t293_ok : checkTreeNode 12 85 4 [0,3,0,1,0,0,0,0,0,2,0] [] [] t293 = true := by
  decide +kernel
def t292 : CertTree := (.branch false t1250 [(1,t1251),(2,t1252),(4,t1253),(5,t1254),(6,t1255),(7,t1256),(8,t1257),(10,t1258)])
theorem t292_ok : checkTreeNode 12 85 4 [3,0,0,1,0,0,0,0,0,2,0] [] [] t292 = true := by
  dsimp only [t292, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t1250_ok,t1251_ok,t1252_ok,t1253_ok,t1254_ok,t1255_ok,t1256_ok,t1257_ok,t1258_ok]
  decide +kernel
def t291 : CertTree := (.dual 48 [(2,p 0x5cb5a8baeba688e520d2cb),(1,p 0x5cb5a8bae9a278c520b249),(2,p 0x5cb5a8bae8a278c5209249),(3,p 0x5cb5a8ba289e68a52071c7),(1,p 0x172d6a2279a294a145),(15,p 0x16b583)] [])
theorem t291_ok : checkTreeNode 12 85 4 [0,0,0,1,0,0,0,0,0,2,0] [3] [] t291 = true := by
  decide +kernel
def t290 : CertTree := (.branch false t1241 [(0,t1242),(2,t1243),(4,t1244),(5,t1245),(6,t1246),(7,t1247),(8,t1248),(9,t1249)])
theorem t290_ok : checkTreeNode 12 85 4 [0,2,0,1,0,0,0,0,0,0,3] [] [] t290 = true := by
  dsimp only [t290, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t1241_ok,t1242_ok,t1243_ok,t1244_ok,t1245_ok,t1246_ok,t1247_ok,t1248_ok,t1249_ok]
  decide +kernel
def t289 : CertTree := (.dual 8 [(1,p 0x2e5ad45d75513c729058a3109),(1,p 0x172d6a0c6305),(2,p 0x16b583)] [])
theorem t289_ok : checkTreeNode 12 85 4 [0,2,0,1,0,0,0,0,0,3,0] [] [] t289 = true := by
  decide +kernel
def t288 : CertTree := (.dual 10000 [(222,p 0x2eb96a4975d344729068a310b),(111,p 0x2eb96a4974d13c72905883109),(889,p 0x2eb96a4974d13c62905883109),(111,p 0x2eb96a4954cf3c62905883109),(389,p 0x175cb52479e58a5205),(111,p 0x5ca52878c6305),(223,p 0x2d6b0c6305),(3000,p 0x16b583)] [])
theorem t288_ok : checkTreeNode 12 85 4 [0,2,0,1,0,0,0,0,3,0,0] [] [] t288 = true := by
  decide +kernel
def t287 : CertTree := (.dual 9999 [(333,p 0x2ebae5a505d344729068a310b),(667,p 0x2ebae5a504d13c62905883109),(333,p 0x2ebae5a504513c62904883109),(667,p 0x172d4a1e68a5285),(3000,p 0x16b583)] [])
theorem t287_ok : checkTreeNode 12 85 4 [0,2,0,1,0,0,0,3,0,0,0] [] [] t287 = true := by
  decide +kernel
def t286 : CertTree := (.dual 10002 [(213,p 0x2ebaeb9683933c729058a310b),(425,p 0x2ebaeb9683913c729058a310b),(213,p 0x2ebaeb9683913c729058a3109),(426,p 0x2ebae99283913c72904883109),(425,p 0x172d4a0e6305),(3404,p 0x16b583)] [])
theorem t286_ok : checkTreeNode 12 85 4 [0,2,0,1,0,0,3,0,0,0,0] [] [] t286 = true := by
  decide +kernel
def t285 : CertTree := (.dual 10000 [(306,p 0x2ebaebae59cc44829078c310d),(102,p 0x2ebaeba641cc3c729068a3109),(816,p 0x2ebaeba241cc3c62904883109),(103,p 0xbaeba278e730d18a4083185),(408,p 0x5d725290e7385),(153,p 0xb94a505),(51,p 0xb94a503),(3112,p 0x16b583)] [])
theorem t285_ok : checkTreeNode 12 85 4 [0,2,0,1,0,3,0,0,0,0,0] [] [] t285 = true := by
  decide +kernel
def t284 : CertTree := (.dual 10003 [(81,p 0x2ebaebae990628731068c310d),(651,p 0x2ebaebae990628731068a310b),(81,p 0x2ebaeba688e628731068a310b),(163,p 0x2ebaeba688e62863105883109),(81,p 0x2ebaea9e78e62863105883109),(163,p 0xbae5a523cd18c50c6205),(4552,p 0x16b583)] [])
theorem t284_ok : checkTreeNode 12 85 4 [0,2,0,1,3,0,0,0,0,0,0] [] [] t284 = true := by
  decide +kernel
def t283 : CertTree := (.dual 48 [(2,p 0x2ebaebae9a2394818a30a510b),(1,p 0x175d75d344f18a40a5189),(2,p 0xbaebae8a278c5209),(3,p 0xbaeba289e68a5207),(1,p 0x5cb52889e68a5285),(15,p 0x16b583)] [])
theorem t283_ok : checkTreeNode 12 85 4 [0,2,3,1,0,0,0,0,0,0,0] [] [] t283 = true := by
  decide +kernel
def t282 : CertTree := (.dual 10003 [(1429,p 0x2ebaeba689e39482c418820c2),(1428,p 0x2e5294)] [])
theorem t282_ok : checkTreeNode 12 85 4 [3,2,0,1,0,0,0,0,0,0,0] [] [] t282 = true := by
  decide +kernel
def t281 : CertTree := (.dual 48 [(2,p 0x5d75d75d344729068a310b),(1,p 0x5d75d74d13c62905883109),(2,p 0x5d75d74513c62904883109),(3,p 0x5d75d144f3452903863107),(1,p 0x5cb52889e68a5285),(15,p 0x16b583)] [])
theorem t281_ok : checkTreeNode 12 85 4 [0,2,0,1,0,0,0,0,0,0,0] [3] [] t281 = true := by
  decide +kernel
def t58 : CertTree := (.dual 10000 [(106,p 0x5d75d72d072e598a4513cf),(639,p 0x5d75d72d0722418a3cb2cb),(851,p 0x5d75d121071e318a2c71c7),(106,p 0xbae4a52145),(3298,p 0x16b583)] [])
theorem t58_ok : checkTreeNode 12 85 3 [0,0,0,0,1,0,2,0,0,0,0] [] [] t58 = true := by
  decide +kernel
def t57 : CertTree := (.dual 10003 [(349,p 0x5d75d75cb39859ca44d34d),(297,p 0x5d75d744839841ca34d34d),(78,p 0x5d75d744739839ca3471c7),(658,p 0x2ebae8a239cc2c71c7),(13,p 0xbaea9084071c7),(259,p 0x2ebaa4210145),(13,p 0x5cb5284210145),(3333,p 0x16b583)] [])
theorem t57_ok : checkTreeNode 12 85 3 [0,0,0,0,1,2,0,0,0,0,0] [] [] t57 = true := by
  decide +kernel
def t56 : CertTree := (.dual 10003 [(81,p 0x5d75d75d320c50e620d34d),(651,p 0x5d75d75d320c50e620d2cb),(81,p 0x5d75d74d11cc50e620d2cb),(163,p 0x5d75d74d11cc50c620b249),(81,p 0x5d75d53cf1cc50c620b249),(163,p 0x2eb96948f3463143188145),(4552,p 0x16b583)] [])
theorem t56_ok : checkTreeNode 12 85 3 [0,0,0,2,1,0,0,0,0,0,0] [] [] t56 = true := by
  decide +kernel
def t55 : CertTree := (.dual 10000 [(588,p 0x5d75d75d320c51e31062cb),(294,p 0x5d75d755120c51a31062cb),(147,p 0x5d75d144f1cc51629061c7),(368,p 0xbaeba279a318a1c7),(221,p 0xbae9a279a318a1c7),(735,p 0xb94a503),(2647,p 0x16b583)] [])
theorem t55_ok : checkTreeNode 12 85 3 [0,0,2,0,1,0,0,0,0,0,0] [] [] t55 = true := by
  decide +kernel
def t52 : CertTree := (.dual 48 [(2,p 0xbaebaeba6418a3cd2cb),(1,p 0xbaebae9a2398a34b249),(2,p 0xbaebae8a2398a349249),(3,p 0xbaeba289e318a2c71c7),(1,p 0xb96a5113c63182108145),(15,p 0x16b583)] [])
theorem t52_ok : checkTreeNode 12 85 3 [0,0,0,0,1,0,0,0,0,0,0] [2] [] t52 = true := by
  decide +kernel
def t50 : CertTree := (.branch false t291 [(0,t292),(1,t293),(2,t294),(4,t295),(5,t296),(6,t297),(7,t298),(8,t299),(10,t300)])
theorem t50_ok : checkTreeNode 12 85 3 [0,0,0,1,0,0,0,0,0,2,0] [] [] t50 = true := by
  dsimp only [t50, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t291_ok,t292_ok,t293_ok,t294_ok,t295_ok,t296_ok,t297_ok,t298_ok,t299_ok,t300_ok]
  decide +kernel
def t49 : CertTree := (.dual 10000 [(222,p 0x5d72d492eba688e520d2cb),(111,p 0x5d72d492e9a278e520b249),(889,p 0x5d72d492e9a278c520b249),(111,p 0x5d72d492a99e78c520b249),(389,p 0x5d72d491e7962948145),(111,p 0x17294a1e318c145),(223,p 0xb5ac318c145),(3000,p 0x16b583)] [])
theorem t49_ok : checkTreeNode 12 85 3 [0,0,0,1,0,0,0,0,2,0,0] [] [] t49 = true := by
  decide +kernel
def t48 : CertTree := (.dual 9999 [(333,p 0x5d75cb4a0ba688e520d2cb),(667,p 0x5d75cb4a09a278c520b249),(333,p 0x5d75cb4a08a278c5209249),(667,p 0x5cb52879a294a145),(3000,p 0x16b583)] [])
theorem t48_ok : checkTreeNode 12 85 3 [0,0,0,1,0,0,0,2,0,0,0] [] [] t48 = true := by
  decide +kernel
def t47 : CertTree := (.dual 10002 [(213,p 0x5d75d72d072678e520b2cb),(425,p 0x5d75d72d072278e520b2cb),(213,p 0x5d75d72d072278e520b2c9),(426,p 0x5d75d325072278e5209249),(425,p 0x5cb528398c145),(3404,p 0x16b583)] [])
theorem t47_ok : checkTreeNode 12 85 3 [0,0,0,1,0,0,2,0,0,0,0] [] [] t47 = true := by
  decide +kernel
def t46 : CertTree := (.dual 10000 [(306,p 0x5d75d75cb398890520f34d),(102,p 0x5d75d74c839878e520d2c9),(816,p 0x5d75d744839878c5209249),(103,p 0x5d75d13c739868c5209145),(408,p 0x175c94a439ce145),(153,p 0x2e5294145),(51,p 0xb94a503),(3112,p 0x16b583)] [])
theorem t46_ok : checkTreeNode 12 85 3 [0,0,0,1,0,2,0,0,0,0,0] [] [] t46 = true := by
  decide +kernel
def t45 : CertTree := (.dual 10003 [(81,p 0x5d75d75d320c50e620d34d),(651,p 0x5d75d75d320c50e620d2cb),(81,p 0x5d75d74d11cc50e620d2cb),(163,p 0x5d75d74d11cc50c620b249),(81,p 0x5d75d53cf1cc50c620b249),(163,p 0x2eb96948f3463143188145),(4552,p 0x16b583)] [])
theorem t45_ok : checkTreeNode 12 85 3 [0,0,0,1,2,0,0,0,0,0,0] [] [] t45 = true := by
  decide +kernel
def t44 : CertTree := (.dual 48 [(2,p 0x5d75d75d344729031462cb),(1,p 0x5d75d74d13c62902946249),(2,p 0x2ebaeba289e3148249),(3,p 0x2ebae8a279a29481c7),(1,p 0x172d4a2279a294a145),(15,p 0x16b583)] [])
theorem t44_ok : checkTreeNode 12 85 3 [0,0,2,1,0,0,0,0,0,0,0] [] [] t44 = true := by
  decide +kernel
def t43 : CertTree := (.branch false t281 [(0,t282),(2,t283),(4,t284),(5,t285),(6,t286),(7,t287),(8,t288),(9,t289),(10,t290)])
theorem t43_ok : checkTreeNode 12 85 3 [0,2,0,1,0,0,0,0,0,0,0] [] [] t43 = true := by
  dsimp only [t43, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t281_ok,t282_ok,t283_ok,t284_ok,t285_ok,t286_ok,t287_ok,t288_ok,t289_ok,t290_ok]
  decide +kernel
def t41 : CertTree := (.dual 48 [(2,p 0xbaebaeba688e520d2cb),(1,p 0xbaebae9a278c520b249),(2,p 0xbaebae8a278c5209249),(3,p 0xbaeba289e68a52071c7),(1,p 0x172d4a2279a294a145),(15,p 0x16b583)] [])
theorem t41_ok : checkTreeNode 12 85 3 [0,0,0,1,0,0,0,0,0,0,0] [2] [] t41 = true := by
  decide +kernel
def t38 : CertTree := (.dual 10003 [(311,p 0x5d72d492eba689e31062cb),(75,p 0x5d72d492eaa279a2906249),(634,p 0x5d72d492e9a279a2906249),(75,p 0x5d72d492e99e7962906249),(37,p 0x5d72d492699e7962906249),(74,p 0x5d72d492699e79629061c7),(249,p 0x5d72d492679e79221061c7),(75,p 0x5d72d492679e69221061c7),(174,p 0x175cb52479e314a1c7),(75,p 0x175cb52479a314a1c7),(3221,p 0x16b583)] [])
theorem t38_ok : checkTreeNode 12 85 3 [0,0,1,0,0,0,0,0,2,0,0] [] [] t38 = true := by
  decide +kernel
def t37 : CertTree := (.dual 10002 [(196,p 0x5d75cb4a0ba689e31062cb),(196,p 0x5d75cb4a09a289a2906249),(784,p 0x5d75cb4a09a279a2906249),(197,p 0x5d75cb4a08a27962906247),(392,p 0x5cb52889a314a1c7),(196,p 0x172d4a0c6303),(3137,p 0x16b583)] [])
theorem t37_ok : checkTreeNode 12 85 3 [0,0,1,0,0,0,0,2,0,0,0] [] [] t37 = true := by
  decide +kernel
end Pure12L85
