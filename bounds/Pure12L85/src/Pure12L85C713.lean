import Pure12L85C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000

namespace Pure12L85
open LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge
open LeapsInBounds.Golomb
def t207554 : CertTree := (.conflictDup 5 8 8 10)
theorem t207554_ok : checkTreeNode 12 85 15 [4,1,0,6,12,10,3,8,14,7,2] [] [] t207554 = true := by
  decide +kernel
def t207553 : CertTree := (.conflictDup 1 4 5 8)
theorem t207553_ok : checkTreeNode 12 85 15 [4,1,14,6,12,10,3,8,0,7,2] [] [] t207553 = true := by
  decide +kernel
def t207552 : CertTree := (.dual 48 [(2,p 0xb96940b49c4a4c34518828c2),(1,p 0x5cb4a04a4e2c418820c2),(2,p 0x2e5a5024418820c2),(3,p 0x5a521c318818c2)] [])
theorem t207552_ok : checkTreeNode 12 85 15 [4,1,0,6,12,10,3,8,0,7,2] [14] [] t207552 = true := by
  decide +kernel
def t207551 : CertTree := (.conflictDup 4 7 8 11)
theorem t207551_ok : checkTreeNode 12 85 15 [4,1,0,6,12,8,3,10,14,7,2] [] [] t207551 = true := by
  decide +kernel
def t207550 : CertTree := (.conflictDup 1 4 5 8)
theorem t207550_ok : checkTreeNode 12 85 15 [4,1,14,6,12,8,3,10,0,7,2] [] [] t207550 = true := by
  decide +kernel
def t207549 : CertTree := (.dual 48 [(2,p 0xb96940b49c4a4c34518828c2),(1,p 0x5cb4a04a4e2c418820c2),(2,p 0x2e5a5024418820c2),(3,p 0x5a521c318818c2)] [])
theorem t207549_ok : checkTreeNode 12 85 15 [4,1,0,6,12,8,3,10,0,7,2] [14] [] t207549 = true := by
  decide +kernel
def t207548 : CertTree := (.conflictDup 2 4 8 10)
theorem t207548_ok : checkTreeNode 12 85 15 [4,1,14,6,10,8,3,12,13,7,2] [] [] t207548 = true := by
  decide +kernel
def t207547 : CertTree := (.dual 48 [(2,p 0x34518828c2),(1,p 0x2c418820c2),(2,p 0x24418820c2),(3,p 0x1c318818c2)] [])
theorem t207547_ok : checkTreeNode 12 85 15 [4,1,0,6,10,8,3,12,13,7,2] [14] [] t207547 = true := by
  decide +kernel
def t200614 : CertTree := (.branch false t207552 [(2,t207553),(8,t207554)])
theorem t200614_ok : checkTreeNode 12 85 14 [4,1,0,6,12,10,3,8,0,7,2] [] [] t200614 = true := by
  dsimp only [t200614, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t207552_ok,t207553_ok,t207554_ok]
  decide +kernel
def t200613 : CertTree := (.conflictDup 3 5 8 11)
theorem t200613_ok : checkTreeNode 12 85 14 [4,1,0,6,13,8,3,12,10,7,2] [] [] t200613 = true := by
  decide +kernel
def t200612 : CertTree := (.conflictDup 2 4 8 11)
theorem t200612_ok : checkTreeNode 12 85 14 [4,1,13,6,0,8,3,12,10,7,2] [] [] t200612 = true := by
  decide +kernel
def t200611 : CertTree := (.dual 48 [(2,p 0x22394834518828c2),(1,p 0x1e31482c418820c2),(2,p 0x1e314824418820c2),(3,p 0x1a29481c318818c2),(1,p 0x294a)] [])
theorem t200611_ok : checkTreeNode 12 85 14 [4,1,0,6,0,8,3,12,10,7,2] [13] [] t200611 = true := by
  decide +kernel
def t200610 : CertTree := (.conflictDup 4 7 7 9)
theorem t200610_ok : checkTreeNode 12 85 14 [4,1,0,6,12,8,3,13,10,7,2] [] [] t200610 = true := by
  decide +kernel
def t200609 : CertTree := (.conflictDup 2 4 8 11)
theorem t200609_ok : checkTreeNode 12 85 14 [4,1,13,6,12,8,3,0,10,7,2] [] [] t200609 = true := by
  decide +kernel
def t200608 : CertTree := (.dual 48 [(2,p 0xb968389418420a34518828c2),(1,p 0x5c941c420c2c418820c2),(2,p 0x5c841c420c24418820c2),(3,p 0x22420e1c318818c2),(1,p 0x4210)] [])
theorem t200608_ok : checkTreeNode 12 85 14 [4,1,0,6,12,8,3,0,10,7,2] [13] [] t200608 = true := by
  decide +kernel
def t200607 : CertTree := (.branch false t207549 [(2,t207550),(8,t207551)])
theorem t200607_ok : checkTreeNode 12 85 14 [4,1,0,6,12,8,3,10,0,7,2] [] [] t200607 = true := by
  dsimp only [t200607, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t207549_ok,t207550_ok,t207551_ok]
  decide +kernel
def t200606 : CertTree := (.branch false t207547 [(2,t207548)])
theorem t200606_ok : checkTreeNode 12 85 14 [4,1,0,6,10,8,3,12,13,7,2] [] [] t200606 = true := by
  dsimp only [t200606, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t207547_ok,t207548_ok]
  decide +kernel
def t200605 : CertTree := (.conflictDup 0 3 4 6)
theorem t200605_ok : checkTreeNode 12 85 14 [4,1,13,6,10,8,3,12,0,7,2] [] [] t200605 = true := by
  decide +kernel
def t200604 : CertTree := (.dual 48 [(2,p 0xb96940b49c4a4c34518828c2),(1,p 0x5cb4a04a4e2c418820c2),(2,p 0x2e5a5024418820c2),(3,p 0x5a521c318818c2)] [])
theorem t200604_ok : checkTreeNode 12 85 14 [4,1,0,6,10,8,3,12,0,7,2] [13] [] t200604 = true := by
  decide +kernel
def t184447 : CertTree := (.conflictDup 6 8 8 10)
theorem t184447_ok : checkTreeNode 12 85 13 [4,1,0,6,10,11,3,12,8,7,2] [] [] t184447 = true := by
  decide +kernel
def t184446 : CertTree := (.conflictDup 0 3 8 11)
theorem t184446_ok : checkTreeNode 12 85 13 [4,1,12,6,10,11,3,0,8,7,2] [] [] t184446 = true := by
  decide +kernel
def t184445 : CertTree := (.dual 48 [(2,p 0xb968389418420a34518828c2),(1,p 0x5c941c420c2c418820c2),(2,p 0x5c841c420c24418820c2),(3,p 0x22420e1c318818c2),(1,p 0x4210)] [])
theorem t184445_ok : checkTreeNode 12 85 13 [4,1,0,6,10,11,3,0,8,7,2] [12] [] t184445 = true := by
  decide +kernel
def t184444 : CertTree := (.conflictDup 5 8 8 11)
theorem t184444_ok : checkTreeNode 12 85 13 [4,1,0,6,0,10,3,8,12,7,2] [] [] t184444 = true := by
  decide +kernel
def t184443 : CertTree := (.advance 5 7 t200614)
theorem t184443_ok : checkTreeNode 12 85 13 [4,1,0,6,12,10,3,8,0,7,2] [] [] t184443 = true := by
  dsimp only [t184443, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t200614_ok]
  decide +kernel
def t184442 : CertTree := (.conflictDup 1 3 5 7)
theorem t184442_ok : checkTreeNode 12 85 13 [4,1,12,6,0,10,3,8,0,7,2] [] [] t184442 = true := by
  decide +kernel
def t184441 : CertTree := (.dual 48 [(2,p 0x5cb4a05a4e252622394834518828c2),(1,p 0x2e5a5025271e31482c418820c2),(2,p 0x172d281e314824418820c2),(3,p 0x2d291a29481c318818c2),(1,p 0x294a)] [])
theorem t184441_ok : checkTreeNode 12 85 13 [4,1,0,6,0,10,3,8,0,7,2] [12] [] t184441 = true := by
  decide +kernel
def t184440 : CertTree := (.branch false t200611 [(2,t200612),(4,t200613)])
theorem t184440_ok : checkTreeNode 12 85 13 [4,1,0,6,0,8,3,12,10,7,2] [] [] t184440 = true := by
  dsimp only [t184440, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t200611_ok,t200612_ok,t200613_ok]
  decide +kernel
def t184439 : CertTree := (.branch false t200608 [(2,t200609),(7,t200610)])
theorem t184439_ok : checkTreeNode 12 85 13 [4,1,0,6,12,8,3,0,10,7,2] [] [] t184439 = true := by
  dsimp only [t184439, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t200608_ok,t200609_ok,t200610_ok]
  decide +kernel
def t184438 : CertTree := (.conflictDup 1 4 8 11)
theorem t184438_ok : checkTreeNode 12 85 13 [4,1,12,6,0,8,3,0,10,7,2] [] [] t184438 = true := by
  decide +kernel
def t184437 : CertTree := (.dual 48 [(2,p 0x2e5a0e250622394834518828c2),(1,p 0x2e4a0e21061e31482c418820c2),(2,p 0x2e420e21061e314824418820c2),(3,p 0x1121071a29481c318818c2),(1,p 0x8420294a)] [])
theorem t184437_ok : checkTreeNode 12 85 13 [4,1,0,6,0,8,3,0,10,7,2] [12] [] t184437 = true := by
  decide +kernel
def t184436 : CertTree := (.conflictDup 5 8 8 11)
theorem t184436_ok : checkTreeNode 12 85 13 [4,1,0,6,0,8,3,10,12,7,2] [] [] t184436 = true := by
  decide +kernel
def t184435 : CertTree := (.advance 6 8 t200607)
theorem t184435_ok : checkTreeNode 12 85 13 [4,1,0,6,12,8,3,10,0,7,2] [] [] t184435 = true := by
  dsimp only [t184435, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t200607_ok]
  decide +kernel
def t184434 : CertTree := (.conflictDup 1 3 6 8)
theorem t184434_ok : checkTreeNode 12 85 13 [4,1,12,6,0,8,3,10,0,7,2] [] [] t184434 = true := by
  decide +kernel
def t184433 : CertTree := (.dual 48 [(2,p 0x5cb4a05a4e252622394834518828c2),(1,p 0x2e5a5025271e31482c418820c2),(2,p 0x172d281e314824418820c2),(3,p 0x2d291a29481c318818c2),(1,p 0x294a)] [])
theorem t184433_ok : checkTreeNode 12 85 13 [4,1,0,6,0,8,3,10,0,7,2] [12] [] t184433 = true := by
  decide +kernel
def t184432 : CertTree := (.conflictDup 4 7 8 11)
theorem t184432_ok : checkTreeNode 12 85 13 [4,1,0,6,10,8,3,0,12,7,2] [] [] t184432 = true := by
  decide +kernel
def t184431 : CertTree := (.branch false t200604 [(2,t200605),(8,t200606)])
theorem t184431_ok : checkTreeNode 12 85 13 [4,1,0,6,10,8,3,12,0,7,2] [] [] t184431 = true := by
  dsimp only [t184431, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t200604_ok,t200605_ok,t200606_ok]
  decide +kernel
def t184430 : CertTree := (.conflictDup 2 4 4 6)
theorem t184430_ok : checkTreeNode 12 85 13 [4,1,12,6,10,8,3,0,0,7,2] [] [] t184430 = true := by
  decide +kernel
def t184429 : CertTree := (.dual 48 [(2,p 0x2eb968389418420a34518828c2),(1,p 0x175c941c420c2c418820c2),(2,p 0x175c841c420c24418820c2),(3,p 0xba2420e1c318818c2),(1,p 0x4210)] [])
theorem t184429_ok : checkTreeNode 12 85 13 [4,1,0,6,10,8,3,0,0,7,2] [12] [] t184429 = true := by
  decide +kernel
def t184428 : CertTree := (.dual 7 [(1,p 0x22394824418820c2)] [])
theorem t184428_ok : checkTreeNode 12 85 13 [4,1,0,6,0,7,3,12,8,9,2] [] [] t184428 = true := by
  decide +kernel
def t184427 : CertTree := (.conflictDup 4 6 8 11)
theorem t184427_ok : checkTreeNode 12 85 13 [4,1,0,6,12,7,3,0,8,9,2] [] [] t184427 = true := by
  decide +kernel
def t184426 : CertTree := (.conflictDup 1 4 8 11)
theorem t184426_ok : checkTreeNode 12 85 13 [4,1,12,6,0,7,3,0,8,9,2] [] [] t184426 = true := by
  decide +kernel
def t184425 : CertTree := (.dual 48 [(2,p 0x2e5a0e250622394834518828c2),(1,p 0x2e4a0e21061e31482c418820c2),(2,p 0x2e420e21061e314824418820c2),(3,p 0x1121071a29481c318818c2),(1,p 0x8420294a)] [])
theorem t184425_ok : checkTreeNode 12 85 13 [4,1,0,6,0,7,3,0,8,9,2] [12] [] t184425 = true := by
  decide +kernel
def t184424 : CertTree := (.conflictDup 4 7 7 9)
theorem t184424_ok : checkTreeNode 12 85 13 [4,1,0,6,7,11,3,12,9,8,2] [] [] t184424 = true := by
  decide +kernel
def t184423 : CertTree := (.conflictDup 1 4 8 11)
theorem t184423_ok : checkTreeNode 12 85 13 [4,1,12,6,7,11,3,0,9,8,2] [] [] t184423 = true := by
  decide +kernel
def t184422 : CertTree := (.dual 48 [(2,p 0xb968389418420a34518828c2),(1,p 0x5c941c420c2c418820c2),(2,p 0x5c841c420c24418820c2),(3,p 0x22420e1c318818c2),(1,p 0x4210)] [])
theorem t184422_ok : checkTreeNode 12 85 13 [4,1,0,6,7,11,3,0,9,8,2] [12] [] t184422 = true := by
  decide +kernel
def t154957 : CertTree := (.dual 10000 [(526,p 0x2239482c418820c2),(1053,p 0x1e294824418820c2)] [])
theorem t154957_ok : checkTreeNode 12 85 12 [4,1,0,6,0,10,3,11,8,7,2] [] [] t154957 = true := by
  decide +kernel
def t154956 : CertTree := (.conflictDup 3 5 8 11)
theorem t154956_ok : checkTreeNode 12 85 12 [4,1,0,6,11,10,3,0,8,7,2] [] [] t154956 = true := by
  decide +kernel
def t154955 : CertTree := (.conflictDup 2 4 8 11)
theorem t154955_ok : checkTreeNode 12 85 12 [4,1,11,6,0,10,3,0,8,7,2] [] [] t154955 = true := by
  decide +kernel
def t154954 : CertTree := (.dual 48 [(2,p 0x2e5a0e250622394834518828c2),(1,p 0x2e4a0e21061e31482c418820c2),(2,p 0x2e420e21061e314824418820c2),(3,p 0x1121071a29481c318818c2),(1,p 0x8420294a)] [])
theorem t154954_ok : checkTreeNode 12 85 12 [4,1,0,6,0,10,3,0,8,7,2] [11] [] t154954 = true := by
  decide +kernel
def t154953 : CertTree := (.dual 10000 [(556,p 0x4c831441882c518828c2),(555,p 0x44831439882c518828c2)] [])
theorem t154953_ok : checkTreeNode 12 85 12 [4,1,0,6,10,0,3,11,8,7,2] [] [] t154953 = true := by
  decide +kernel
def t154952 : CertTree := (.branch false t184445 [(2,t184446),(7,t184447)])
theorem t154952_ok : checkTreeNode 12 85 12 [4,1,0,6,10,11,3,0,8,7,2] [] [] t154952 = true := by
  dsimp only [t154952, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t184445_ok,t184446_ok,t184447_ok]
  decide +kernel
def t154951 : CertTree := (.conflictDup 2 4 8 11)
theorem t154951_ok : checkTreeNode 12 85 12 [4,1,11,6,10,0,3,0,8,7,2] [] [] t154951 = true := by
  decide +kernel
def t154950 : CertTree := (.dual 48 [(2,p 0x2e5a0e4c8314398834518828c2),(1,p 0x2e4a0e44731431882c418820c2),(2,p 0x2e420e447314318824418820c2),(3,p 0x1121071e318a1c318818c2),(1,p 0x8420318c)] [])
theorem t154950_ok : checkTreeNode 12 85 12 [4,1,0,6,10,0,3,0,8,7,2] [11] [] t154950 = true := by
  decide +kernel
def t154949 : CertTree := (.branch false t184441 [(2,t184442),(4,t184443),(8,t184444)])
theorem t154949_ok : checkTreeNode 12 85 12 [4,1,0,6,0,10,3,8,0,7,2] [] [] t154949 = true := by
  dsimp only [t154949, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t184441_ok,t184442_ok,t184443_ok,t184444_ok]
  decide +kernel
def t154948 : CertTree := (.branch false t184437 [(2,t184438),(4,t184439),(7,t184440)])
theorem t154948_ok : checkTreeNode 12 85 12 [4,1,0,6,0,8,3,0,10,7,2] [] [] t154948 = true := by
  dsimp only [t154948, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t184437_ok,t184438_ok,t184439_ok,t184440_ok]
  decide +kernel
def t154947 : CertTree := (.branch false t184433 [(2,t184434),(4,t184435),(8,t184436)])
theorem t154947_ok : checkTreeNode 12 85 12 [4,1,0,6,0,8,3,10,0,7,2] [] [] t154947 = true := by
  dsimp only [t154947, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t184433_ok,t184434_ok,t184435_ok,t184436_ok]
  decide +kernel
def t154946 : CertTree := (.branch false t184429 [(2,t184430),(7,t184431),(8,t184432)])
theorem t154946_ok : checkTreeNode 12 85 12 [4,1,0,6,10,8,3,0,0,7,2] [] [] t154946 = true := by
  dsimp only [t154946, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t184429_ok,t184430_ok,t184431_ok,t184432_ok]
  decide +kernel
def t154945 : CertTree := (.conflictDup 3 5 6 8)
theorem t154945_ok : checkTreeNode 12 85 12 [4,1,0,6,8,0,3,11,10,7,2] [] [] t154945 = true := by
  decide +kernel
def t154944 : CertTree := (.conflictDup 4 6 8 11)
theorem t154944_ok : checkTreeNode 12 85 12 [4,1,0,6,8,11,3,0,10,7,2] [] [] t154944 = true := by
  decide +kernel
def t154943 : CertTree := (.conflictDup 2 4 8 10)
theorem t154943_ok : checkTreeNode 12 85 12 [4,1,11,6,8,0,3,0,10,7,2] [] [] t154943 = true := by
  decide +kernel
def t154942 : CertTree := (.dual 48 [(2,p 0x2e5a0e4c8314398834518828c2),(1,p 0x2e4a0e44731431882c418820c2),(2,p 0x2e420e447314318824418820c2),(3,p 0x1121071e318a1c318818c2),(1,p 0x8420318c)] [])
theorem t154942_ok : checkTreeNode 12 85 12 [4,1,0,6,8,0,3,0,10,7,2] [11] [] t154942 = true := by
  decide +kernel
def t154941 : CertTree := (.conflictDup 4 6 8 10)
theorem t154941_ok : checkTreeNode 12 85 12 [4,1,0,6,8,10,3,0,11,7,2] [] [] t154941 = true := by
  decide +kernel
def t154940 : CertTree := (.conflictDup 3 5 6 8)
theorem t154940_ok : checkTreeNode 12 85 12 [4,1,0,6,8,10,3,11,0,7,2] [] [] t154940 = true := by
  decide +kernel
def t154939 : CertTree := (.conflictDup 1 4 4 6)
theorem t154939_ok : checkTreeNode 12 85 12 [4,1,11,6,8,10,3,0,0,7,2] [] [] t154939 = true := by
  decide +kernel
def t154938 : CertTree := (.dual 48 [(2,p 0x2eb968389418420a34518828c2),(1,p 0x175c941c420c2c418820c2),(2,p 0x175c841c420c24418820c2),(3,p 0xba2420e1c318818c2),(1,p 0x4210)] [])
theorem t154938_ok : checkTreeNode 12 85 12 [4,1,0,6,8,10,3,0,0,7,2] [11] [] t154938 = true := by
  decide +kernel
def t154937 : CertTree := (.dual 48 [(2,p 0x22394834518828c2),(1,p 0x1e31482c418820c2),(2,p 0x1e314824418820c2),(3,p 0x1a29481c318818c2),(1,p 0x294a)] [])
theorem t154937_ok : checkTreeNode 12 85 12 [4,1,0,6,0,9,3,11,7,8,2] [] [] t154937 = true := by
  decide +kernel
def t154936 : CertTree := (.conflictDup 3 5 8 11)
theorem t154936_ok : checkTreeNode 12 85 12 [4,1,0,6,11,9,3,0,7,8,2] [] [] t154936 = true := by
  decide +kernel
def t154935 : CertTree := (.conflictDup 2 4 8 11)
theorem t154935_ok : checkTreeNode 12 85 12 [4,1,11,6,0,9,3,0,7,8,2] [] [] t154935 = true := by
  decide +kernel
def t154934 : CertTree := (.dual 48 [(2,p 0x2e5a0e250622394834518828c2),(1,p 0x2e4a0e21061e31482c418820c2),(2,p 0x2e420e21061e314824418820c2),(3,p 0x1121071a29481c318818c2),(1,p 0x8420294a)] [])
theorem t154934_ok : checkTreeNode 12 85 12 [4,1,0,6,0,9,3,0,7,8,2] [11] [] t154934 = true := by
  decide +kernel
def t154933 : CertTree := (.branch false t184425 [(2,t184426),(4,t184427),(7,t184428)])
theorem t154933_ok : checkTreeNode 12 85 12 [4,1,0,6,0,7,3,0,8,9,2] [] [] t154933 = true := by
  dsimp only [t154933, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t184425_ok,t184426_ok,t184427_ok,t184428_ok]
  decide +kernel
def t154932 : CertTree := (.dual 10000 [(556,p 0x4c931439882c518828c2),(555,p 0x44831439882c518828c2)] [])
theorem t154932_ok : checkTreeNode 12 85 12 [4,1,0,6,7,0,3,11,9,8,2] [] [] t154932 = true := by
  decide +kernel
def t154931 : CertTree := (.branch false t184422 [(2,t184423),(7,t184424)])
theorem t154931_ok : checkTreeNode 12 85 12 [4,1,0,6,7,11,3,0,9,8,2] [] [] t154931 = true := by
  dsimp only [t154931, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t184422_ok,t184423_ok,t184424_ok]
  decide +kernel
def t154930 : CertTree := (.conflictDup 2 4 8 10)
theorem t154930_ok : checkTreeNode 12 85 12 [4,1,11,6,7,0,3,0,9,8,2] [] [] t154930 = true := by
  decide +kernel
def t154929 : CertTree := (.dual 48 [(2,p 0x2e5a0e4c8314398834518828c2),(1,p 0x2e4a0e44731431882c418820c2),(2,p 0x2e420e447314318824418820c2),(3,p 0x1121071e318a1c318818c2),(1,p 0x8420318c)] [])
theorem t154929_ok : checkTreeNode 12 85 12 [4,1,0,6,7,0,3,0,9,8,2] [11] [] t154929 = true := by
  decide +kernel
def t114926 : CertTree := (.dual 7 [(1,p 0x89e39482c418820c2)] [])
theorem t114926_ok : checkTreeNode 12 85 11 [4,1,0,6,0,0,3,10,8,7,2] [] [] t114926 = true := by
  decide +kernel
def t114925 : CertTree := (.branch false t154954 [(2,t154955),(4,t154956),(7,t154957)])
theorem t114925_ok : checkTreeNode 12 85 11 [4,1,0,6,0,10,3,0,8,7,2] [] [] t114925 = true := by
  dsimp only [t114925, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t154954_ok,t154955_ok,t154956_ok,t154957_ok]
  decide +kernel
def t114924 : CertTree := (.branch false t154950 [(2,t154951),(5,t154952),(7,t154953)])
theorem t114924_ok : checkTreeNode 12 85 11 [4,1,0,6,10,0,3,0,8,7,2] [] [] t114924 = true := by
  dsimp only [t114924, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t154950_ok,t154951_ok,t154952_ok,t154953_ok]
  decide +kernel
def t114923 : CertTree := (.conflictDup 1 4 8 11)
theorem t114923_ok : checkTreeNode 12 85 11 [4,1,10,6,0,0,3,0,8,7,2] [] [] t114923 = true := by
  decide +kernel
def t114922 : CertTree := (.dual 48 [(2,p 0x5cb41c9a2394834518828c2),(1,p 0x5c941c89e31482c418820c2),(2,p 0x5c841c89e314824418820c2),(3,p 0x44841c79a29481c318818c2),(1,p 0x21081a294a)] [])
theorem t114922_ok : checkTreeNode 12 85 11 [4,1,0,6,0,0,3,0,8,7,2] [10] [] t114922 = true := by
  decide +kernel
def t114921 : CertTree := (.dual 7 [(1,p 0x89e39482c418820c2)] [])
theorem t114921_ok : checkTreeNode 12 85 11 [4,1,0,6,0,0,3,8,10,7,2] [] [] t114921 = true := by
  decide +kernel
def t114920 : CertTree := (.advance 6 8 t154949)
theorem t114920_ok : checkTreeNode 12 85 11 [4,1,0,6,0,10,3,8,0,7,2] [] [] t114920 = true := by
  dsimp only [t114920, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t154949_ok]
  decide +kernel
def t114919 : CertTree := (.dual 10000 [(556,p 0x5cb4a05a4e4c831439882c518828c2),(555,p 0x5cb4a0524e44831439882c518828c2)] [])
theorem t114919_ok : checkTreeNode 12 85 11 [4,1,0,6,10,0,3,8,0,7,2] [] [] t114919 = true := by
  decide +kernel
def t114918 : CertTree := (.conflictDup 1 3 6 8)
theorem t114918_ok : checkTreeNode 12 85 11 [4,1,10,6,0,0,3,8,0,7,2] [] [] t114918 = true := by
  decide +kernel
def t114917 : CertTree := (.dual 48 [(2,p 0xb96940b49c9a2394834518828c2),(1,p 0xb96940949c89e31482c418820c2),(2,p 0x5cb4a089e314824418820c2),(3,p 0xb4a479a29481c318818c2),(1,p 0x1a294a)] [])
theorem t114917_ok : checkTreeNode 12 85 11 [4,1,0,6,0,0,3,8,0,7,2] [10] [] t114917 = true := by
  decide +kernel
def t114916 : CertTree := (.advance 5 7 t154948)
theorem t114916_ok : checkTreeNode 12 85 11 [4,1,0,6,0,8,3,0,10,7,2] [] [] t114916 = true := by
  dsimp only [t114916, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t154948_ok]
  decide +kernel
def t114915 : CertTree := (.advance 5 7 t154947)
theorem t114915_ok : checkTreeNode 12 85 11 [4,1,0,6,0,8,3,10,0,7,2] [] [] t114915 = true := by
  dsimp only [t114915, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t154947_ok]
  decide +kernel
def t114914 : CertTree := (.advance 5 7 t154946)
theorem t114914_ok : checkTreeNode 12 85 11 [4,1,0,6,10,8,3,0,0,7,2] [] [] t114914 = true := by
  dsimp only [t114914, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t154946_ok]
  decide +kernel
def t114913 : CertTree := (.conflictDup 1 3 5 7)
theorem t114913_ok : checkTreeNode 12 85 11 [4,1,10,6,0,8,3,0,0,7,2] [] [] t114913 = true := by
  decide +kernel
def t114912 : CertTree := (.dual 48 [(2,p 0xbae5a0e250622394834518828c2),(1,p 0xbae4a0e21061e31482c418820c2),(2,p 0xbae420e21061e314824418820c2),(3,p 0x5d121071a29481c318818c2),(1,p 0x8420294a)] [])
theorem t114912_ok : checkTreeNode 12 85 11 [4,1,0,6,0,8,3,0,0,7,2] [10] [] t114912 = true := by
  decide +kernel
def t114911 : CertTree := (.branch false t154942 [(2,t154943),(5,t154944),(7,t154945)])
theorem t114911_ok : checkTreeNode 12 85 11 [4,1,0,6,8,0,3,0,10,7,2] [] [] t114911 = true := by
  dsimp only [t114911, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t154942_ok,t154943_ok,t154944_ok,t154945_ok]
  decide +kernel
def t114910 : CertTree := (.dual 10000 [(556,p 0x5cb4a05a4e4c831439882c518828c2),(555,p 0x5cb4a0524e44831439882c518828c2)] [])
theorem t114910_ok : checkTreeNode 12 85 11 [4,1,0,6,8,0,3,10,0,7,2] [] [] t114910 = true := by
  decide +kernel
def t114909 : CertTree := (.branch false t154938 [(2,t154939),(7,t154940),(8,t154941)])
theorem t114909_ok : checkTreeNode 12 85 11 [4,1,0,6,8,10,3,0,0,7,2] [] [] t114909 = true := by
  dsimp only [t114909, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t154938_ok,t154939_ok,t154940_ok,t154941_ok]
  decide +kernel
def t114908 : CertTree := (.dual 48 [(2,p 0x175cb41c99062873103186),(1,p 0xbae4a0e4473143188),(2,p 0xbae420e4473143188),(3,p 0x5d121071e318a),(1,p 0x8420318c)] [])
theorem t114908_ok : checkTreeNode 12 85 11 [4,1,10,6,8,0,3,0,0,7,2] [] [] t114908 = true := by
  decide +kernel
def t114907 : CertTree := (.dual 48 [(2,p 0xbae5a0e4c8314398834518828c2),(1,p 0xbae4a0e44731431882c418820c2),(2,p 0xbae420e447314318824418820c2),(3,p 0x5d121071e318a1c318818c2),(1,p 0x8420318c)] [])
theorem t114907_ok : checkTreeNode 12 85 11 [4,1,0,6,8,0,3,0,0,7,2] [10] [] t114907 = true := by
  decide +kernel
def t114906 : CertTree := (.branch false t154934 [(2,t154935),(4,t154936),(7,t154937)])
theorem t114906_ok : checkTreeNode 12 85 11 [4,1,0,6,0,9,3,0,7,8,2] [] [] t114906 = true := by
  dsimp only [t114906, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t154934_ok,t154935_ok,t154936_ok,t154937_ok]
  decide +kernel
def t114905 : CertTree := (.dual 10000 [(556,p 0x44831439882c518828c2),(555,p 0x44731439882c518828c2),(1667,p 0x318c)] [])
theorem t114905_ok : checkTreeNode 12 85 11 [4,1,0,6,8,0,3,10,7,9,2] [] [] t114905 = true := by
  decide +kernel
def t114904 : CertTree := (.conflictDup 4 6 8 11)
theorem t114904_ok : checkTreeNode 12 85 11 [4,1,0,6,8,10,3,0,7,9,2] [] [] t114904 = true := by
  decide +kernel
def t114903 : CertTree := (.conflictDup 1 3 9 11)
theorem t114903_ok : checkTreeNode 12 85 11 [4,1,10,6,8,0,3,0,7,9,2] [] [] t114903 = true := by
  decide +kernel
def t114902 : CertTree := (.dual 48 [(2,p 0x2e5a0e4c8314398834518828c2),(1,p 0x2e4a0e44731431882c418820c2),(2,p 0x2e420e447314318824418820c2),(3,p 0x1121071e318a1c318818c2),(1,p 0x8420318c)] [])
theorem t114902_ok : checkTreeNode 12 85 11 [4,1,0,6,8,0,3,0,7,9,2] [10] [] t114902 = true := by
  decide +kernel
def t114901 : CertTree := (.advance 9 11 t154933)
theorem t114901_ok : checkTreeNode 12 85 11 [4,1,0,6,0,7,3,0,8,9,2] [] [] t114901 = true := by
  dsimp only [t114901, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t154933_ok]
  decide +kernel
def t114900 : CertTree := (.branch false t154929 [(2,t154930),(5,t154931),(7,t154932)])
theorem t114900_ok : checkTreeNode 12 85 11 [4,1,0,6,7,0,3,0,9,8,2] [] [] t114900 = true := by
  dsimp only [t114900, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t154929_ok,t154930_ok,t154931_ok,t154932_ok]
  decide +kernel
def t114899 : CertTree := (.conflictDup 3 5 6 8)
theorem t114899_ok : checkTreeNode 12 85 11 [4,1,0,6,7,0,3,10,8,9,2] [] [] t114899 = true := by
  decide +kernel
def t114898 : CertTree := (.conflictDup 4 6 8 10)
theorem t114898_ok : checkTreeNode 12 85 11 [4,1,0,6,7,10,3,0,8,9,2] [] [] t114898 = true := by
  decide +kernel
def t114897 : CertTree := (.conflictDup 1 3 9 11)
theorem t114897_ok : checkTreeNode 12 85 11 [4,1,10,6,7,0,3,0,8,9,2] [] [] t114897 = true := by
  decide +kernel
def t114896 : CertTree := (.dual 48 [(2,p 0x2e5a0e4c8314398834518828c2),(1,p 0x2e4a0e44731431882c418820c2),(2,p 0x2e420e447314318824418820c2),(3,p 0x1121071e318a1c318818c2),(1,p 0x8420318c)] [])
theorem t114896_ok : checkTreeNode 12 85 11 [4,1,0,6,7,0,3,0,8,9,2] [10] [] t114896 = true := by
  decide +kernel
def t75730 : CertTree := (.branch false t114922 [(2,t114923),(4,t114924),(5,t114925),(7,t114926)])
theorem t75730_ok : checkTreeNode 12 85 10 [4,1,0,6,0,0,3,0,8,7,2] [] [] t75730 = true := by
  dsimp only [t75730, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t114922_ok,t114923_ok,t114924_ok,t114925_ok,t114926_ok]
  decide +kernel
def t75729 : CertTree := (.branch false t114917 [(2,t114918),(4,t114919),(5,t114920),(8,t114921)])
theorem t75729_ok : checkTreeNode 12 85 10 [4,1,0,6,0,0,3,8,0,7,2] [] [] t75729 = true := by
  dsimp only [t75729, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t114917_ok,t114918_ok,t114919_ok,t114920_ok,t114921_ok]
  decide +kernel
def t75728 : CertTree := (.branch false t114912 [(2,t114913),(4,t114914),(7,t114915),(8,t114916)])
theorem t75728_ok : checkTreeNode 12 85 10 [4,1,0,6,0,8,3,0,0,7,2] [] [] t75728 = true := by
  dsimp only [t75728, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t114912_ok,t114913_ok,t114914_ok,t114915_ok,t114916_ok]
  decide +kernel
def t75727 : CertTree := (.branch false t114907 [(2,t114908),(5,t114909),(7,t114910),(8,t114911)])
theorem t75727_ok : checkTreeNode 12 85 10 [4,1,0,6,8,0,3,0,0,7,2] [] [] t75727 = true := by
  dsimp only [t75727, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t114907_ok,t114908_ok,t114909_ok,t114910_ok,t114911_ok]
  decide +kernel
def t75726 : CertTree := (.dual 48 [(2,p 0x9a2394834518828c2),(1,p 0x89e31482c418820c2),(2,p 0x89e314824418820c2),(3,p 0x79a29481c318818c2),(1,p 0x1a294a)] [])
theorem t75726_ok : checkTreeNode 12 85 10 [4,1,0,6,0,0,3,9,7,8,2] [] [] t75726 = true := by
  decide +kernel
def t75725 : CertTree := (.advance 9 11 t114906)
theorem t75725_ok : checkTreeNode 12 85 10 [4,1,0,6,0,9,3,0,7,8,2] [] [] t75725 = true := by
  dsimp only [t75725, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t114906_ok]
  decide +kernel
def t75724 : CertTree := (.conflictDup 3 5 8 10)
theorem t75724_ok : checkTreeNode 12 85 10 [4,1,0,6,9,0,3,0,7,8,2] [] [] t75724 = true := by
  decide +kernel
def t75723 : CertTree := (.conflictDup 1 3 9 11)
theorem t75723_ok : checkTreeNode 12 85 10 [4,1,9,6,0,0,3,0,7,8,2] [] [] t75723 = true := by
  decide +kernel
def t75722 : CertTree := (.dual 48 [(2,p 0x5cb41c9a2394834518828c2),(1,p 0x5c941c89e31482c418820c2),(2,p 0x5c841c89e314824418820c2),(3,p 0x44841c79a29481c318818c2),(1,p 0x21081a294a)] [])
theorem t75722_ok : checkTreeNode 12 85 10 [4,1,0,6,0,0,3,0,7,8,2] [9] [] t75722 = true := by
  decide +kernel
def t75721 : CertTree := (.conflictDup 5 7 9 11)
theorem t75721_ok : checkTreeNode 12 85 10 [4,1,0,6,0,8,3,0,7,9,2] [] [] t75721 = true := by
  decide +kernel
def t75720 : CertTree := (.dual 48 [(2,p 0x5cb5245a902d4722394834518828c2),(1,p 0x2e5a922d481e31482c418820c2),(2,p 0x2e5a922d481e314824418820c2),(3,p 0x172d491a29481c318818c2),(1,p 0xb528294a)] [])
theorem t75720_ok : checkTreeNode 12 85 10 [4,1,0,6,0,8,3,9,7,0,2] [] [] t75720 = true := by
  decide +kernel
def t75719 : CertTree := (.dual 10005 [(667,p 0xb96a4972d0716830941442083c718838c2),(1666,p 0x5a94)] [])
theorem t75719_ok : checkTreeNode 12 85 10 [4,1,0,6,9,8,3,0,7,0,2] [] [] t75719 = true := by
  decide +kernel
def t75718 : CertTree := (.dual 10001 [(1667,p 0x172d49264a0e21061e3148),(1666,p 0x16a508420294a)] [])
theorem t75718_ok : checkTreeNode 12 85 10 [4,1,9,6,0,8,3,0,7,0,2] [] [] t75718 = true := by
  decide +kernel
def t75717 : CertTree := (.dual 48 [(2,p 0x172d492e5a0e250622394834518828c2),(1,p 0x172d492e4a0e21061e31482c418820c2),(2,p 0x172d492e420e21061e314824418820c2),(3,p 0xb96a49121071a29481c318818c2),(1,p 0x16a508420294a)] [])
theorem t75717_ok : checkTreeNode 12 85 10 [4,1,0,6,0,8,3,0,7,0,2] [9] [] t75717 = true := by
  decide +kernel
def t75716 : CertTree := (.branch false t114902 [(2,t114903),(5,t114904),(7,t114905)])
theorem t75716_ok : checkTreeNode 12 85 10 [4,1,0,6,8,0,3,0,7,9,2] [] [] t75716 = true := by
  dsimp only [t75716, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t114902_ok,t114903_ok,t114904_ok,t114905_ok]
  decide +kernel
def t75715 : CertTree := (.dual 9999 [(833,p 0xb96a48b5205a8e4c931439882c518828c2),(278,p 0xb96a48b5205a8e44731431882c518828c2)] [])
theorem t75715_ok : checkTreeNode 12 85 10 [4,1,0,6,8,0,3,9,7,0,2] [] [] t75715 = true := by
  decide +kernel
def t75714 : CertTree := (.dual 15 [(1,p 0xb96a4972d0716830941442083c718838c2)] [])
theorem t75714_ok : checkTreeNode 12 85 10 [4,1,0,6,8,9,3,0,7,0,2] [] [] t75714 = true := by
  decide +kernel
def t75713 : CertTree := (.conflictDup 0 3 3 5)
theorem t75713_ok : checkTreeNode 12 85 10 [4,1,9,6,8,0,3,0,7,0,2] [] [] t75713 = true := by
  decide +kernel
def t75712 : CertTree := (.dual 48 [(2,p 0x172d492e5a0e4c8314398834518828c2),(1,p 0x172d492e4a0e44731431882c418820c2),(2,p 0x172d492e420e447314318824418820c2),(3,p 0xb96a49121071e318a1c318818c2),(1,p 0x16a508420318c)] [])
theorem t75712_ok : checkTreeNode 12 85 10 [4,1,0,6,8,0,3,0,7,0,2] [9] [] t75712 = true := by
  decide +kernel
def t75711 : CertTree := (.advance 5 7 t114901)
theorem t75711_ok : checkTreeNode 12 85 10 [4,1,0,6,0,7,3,0,8,9,2] [] [] t75711 = true := by
  dsimp only [t75711, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t114901_ok]
  decide +kernel
def t75710 : CertTree := (.dual 48 [(2,p 0x5cb5245a902d4722394834518828c2),(1,p 0x2e5a922d481e31482c418820c2),(2,p 0x2e5a922d481e314824418820c2),(3,p 0x172d491a29481c318818c2),(1,p 0xb528294a)] [])
theorem t75710_ok : checkTreeNode 12 85 10 [4,1,0,6,0,7,3,9,8,0,2] [] [] t75710 = true := by
  decide +kernel
def t75709 : CertTree := (.dual 10005 [(667,p 0xb96a4972d0716830941442083c718838c2),(1666,p 0x5a94)] [])
theorem t75709_ok : checkTreeNode 12 85 10 [4,1,0,6,9,7,3,0,8,0,2] [] [] t75709 = true := by
  decide +kernel
def t75708 : CertTree := (.conflictDup 1 3 5 7)
theorem t75708_ok : checkTreeNode 12 85 10 [4,1,9,6,0,7,3,0,8,0,2] [] [] t75708 = true := by
  decide +kernel
def t75707 : CertTree := (.dual 48 [(2,p 0x172d492e5a0e250622394834518828c2),(1,p 0x172d492e4a0e21061e31482c418820c2),(2,p 0x172d492e420e21061e314824418820c2),(3,p 0xb96a49121071a29481c318818c2),(1,p 0x16a508420294a)] [])
theorem t75707_ok : checkTreeNode 12 85 10 [4,1,0,6,0,7,3,0,8,0,2] [9] [] t75707 = true := by
  decide +kernel
def t75706 : CertTree := (.advance 9 11 t114900)
theorem t75706_ok : checkTreeNode 12 85 10 [4,1,0,6,7,0,3,0,9,8,2] [] [] t75706 = true := by
  dsimp only [t75706, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t114900_ok]
  decide +kernel
def t75705 : CertTree := (.dual 10 [(1,p 0x5cb4a05a4e4c8314398834518828c2)] [])
theorem t75705_ok : checkTreeNode 12 85 10 [4,1,0,6,7,0,3,9,0,8,2] [] [] t75705 = true := by
  decide +kernel
def t75704 : CertTree := (.dual 10005 [(667,p 0x5d72d0716830941442083c718838c2),(1333,p 0x4a52)] [])
theorem t75704_ok : checkTreeNode 12 85 10 [4,1,0,6,7,9,3,0,0,8,2] [] [] t75704 = true := by
  decide +kernel
def t75703 : CertTree := (.conflictDup 1 3 9 11)
theorem t75703_ok : checkTreeNode 12 85 10 [4,1,9,6,7,0,3,0,0,8,2] [] [] t75703 = true := by
  decide +kernel
def t75702 : CertTree := (.dual 48 [(2,p 0xbae5a0e4c8314398834518828c2),(1,p 0xbae4a0e44731431882c418820c2),(2,p 0xbae420e447314318824418820c2),(3,p 0x5d121071e318a1c318818c2),(1,p 0x8420318c)] [])
theorem t75702_ok : checkTreeNode 12 85 10 [4,1,0,6,7,0,3,0,0,8,2] [9] [] t75702 = true := by
  decide +kernel
def t75701 : CertTree := (.branch false t114896 [(2,t114897),(5,t114898),(7,t114899)])
theorem t75701_ok : checkTreeNode 12 85 10 [4,1,0,6,7,0,3,0,8,9,2] [] [] t75701 = true := by
  dsimp only [t75701, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t114896_ok,t114897_ok,t114898_ok,t114899_ok]
  decide +kernel
def t75700 : CertTree := (.dual 9999 [(833,p 0xb96a48b5205a8e4c931439882c518828c2),(278,p 0xb96a48b5205a8e44731431882c518828c2)] [])
theorem t75700_ok : checkTreeNode 12 85 10 [4,1,0,6,7,0,3,9,8,0,2] [] [] t75700 = true := by
  decide +kernel
def t75699 : CertTree := (.dual 10002 [(667,p 0xb96a4972d07128308414420834618828c2),(333,p 0x2e5a9254941c420c2c518820c2)] [])
theorem t75699_ok : checkTreeNode 12 85 10 [4,1,0,6,7,9,3,0,8,0,2] [] [] t75699 = true := by
  decide +kernel
def t75698 : CertTree := (.dual 48 [(2,p 0x2e5a925cb41c99062873103186),(1,p 0x172d492e4a0e4473143188),(2,p 0x172d492e420e4473143188),(3,p 0xb96a49121071e318a),(1,p 0x16a508420318c)] [])
theorem t75698_ok : checkTreeNode 12 85 10 [4,1,9,6,7,0,3,0,8,0,2] [] [] t75698 = true := by
  decide +kernel
def t75697 : CertTree := (.dual 48 [(2,p 0x172d492e5a0e4c8314398834518828c2),(1,p 0x172d492e4a0e44731431882c418820c2),(2,p 0x172d492e420e447314318824418820c2),(3,p 0xb96a49121071e318a1c318818c2),(1,p 0x16a508420318c)] [])
theorem t75697_ok : checkTreeNode 12 85 10 [4,1,0,6,7,0,3,0,8,0,2] [9] [] t75697 = true := by
  decide +kernel
def t40811 : CertTree := (.advance 9 11 t75730)
theorem t40811_ok : checkTreeNode 12 85 9 [4,1,0,6,0,0,3,0,8,7,2] [] [] t40811 = true := by
  dsimp only [t40811, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t75730_ok]
  decide +kernel
def t40810 : CertTree := (.advance 9 11 t75729)
theorem t40810_ok : checkTreeNode 12 85 9 [4,1,0,6,0,0,3,8,0,7,2] [] [] t40810 = true := by
  dsimp only [t40810, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t75729_ok]
  decide +kernel
def t40809 : CertTree := (.advance 9 11 t75728)
theorem t40809_ok : checkTreeNode 12 85 9 [4,1,0,6,0,8,3,0,0,7,2] [] [] t40809 = true := by
  dsimp only [t40809, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t75728_ok]
  decide +kernel
def t40808 : CertTree := (.advance 9 11 t75727)
theorem t40808_ok : checkTreeNode 12 85 9 [4,1,0,6,8,0,3,0,0,7,2] [] [] t40808 = true := by
  dsimp only [t40808, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t75727_ok]
  decide +kernel
def t40807 : CertTree := (.conflictDup 1 3 9 11)
theorem t40807_ok : checkTreeNode 12 85 9 [4,1,8,6,0,0,3,0,0,7,2] [] [] t40807 = true := by
  decide +kernel
def t40806 : CertTree := (.dual 48 [(2,p 0x175cb41c9a2394834518828c2),(1,p 0x175c941c89e31482c418820c2),(2,p 0x175c841c89e314824418820c2),(3,p 0x1744841c79a29481c318818c2),(1,p 0x21081a294a)] [])
theorem t40806_ok : checkTreeNode 12 85 9 [4,1,0,6,0,0,3,0,0,7,2] [8] [] t40806 = true := by
  decide +kernel
def t40805 : CertTree := (.branch false t75722 [(2,t75723),(4,t75724),(5,t75725),(7,t75726)])
theorem t40805_ok : checkTreeNode 12 85 9 [4,1,0,6,0,0,3,0,7,8,2] [] [] t40805 = true := by
  dsimp only [t40805, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t75722_ok,t75723_ok,t75724_ok,t75725_ok,t75726_ok]
  decide +kernel
def t40804 : CertTree := (.dual 9999 [(345,p 0x172d4916a40b51c9a239482c518828c2),(460,p 0x172d4916a40b51c99e39482c518828c2),(344,p 0x172d4916a40b51c99e394824418820c2),(115,p 0x172d4916a40a51c89a294824418820c2)] [])
theorem t40804_ok : checkTreeNode 12 85 9 [4,1,0,6,0,0,3,8,7,0,2] [] [] t40804 = true := by
  decide +kernel
def t40803 : CertTree := (.branch false t75717 [(2,t75718),(4,t75719),(7,t75720),(9,t75721)])
theorem t40803_ok : checkTreeNode 12 85 9 [4,1,0,6,0,8,3,0,7,0,2] [] [] t40803 = true := by
  dsimp only [t40803, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t75717_ok,t75718_ok,t75719_ok,t75720_ok,t75721_ok]
  decide +kernel
def t40802 : CertTree := (.branch false t75712 [(2,t75713),(5,t75714),(7,t75715),(9,t75716)])
theorem t40802_ok : checkTreeNode 12 85 9 [4,1,0,6,8,0,3,0,7,0,2] [] [] t40802 = true := by
  dsimp only [t40802, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t75712_ok,t75713_ok,t75714_ok,t75715_ok,t75716_ok]
  decide +kernel
def t40801 : CertTree := (.dual 10003 [(105,p 0x172d492e5a0e5d31ca40e51872883942),(93,p 0x172d492e5a0e54f1ca40a51852882942),(513,p 0x172d492e5a0e4cf1ca40a51852882942),(93,p 0x2e5a925cb41c99e3948),(24,p 0x2e5a924c941c99e3948),(652,p 0x2e5a9244841c79a2948),(105,p 0x172d491e294a),(35,p 0x5cb524398c)] [])
theorem t40801_ok : checkTreeNode 12 85 9 [4,1,8,6,0,0,3,0,7,0,2] [] [] t40801 = true := by
  decide +kernel
def t40800 : CertTree := (.dual 48 [(2,p 0x2e5a925cb41c9a2394834518828c2),(1,p 0x2e5a925c941c89e31482c418820c2),(2,p 0x2e5a925c841c89e314824418820c2),(3,p 0x2e5a9244841c79a29481c318818c2),(1,p 0x5a9421081a294a)] [])
theorem t40800_ok : checkTreeNode 12 85 9 [4,1,0,6,0,0,3,0,7,0,2] [8] [] t40800 = true := by
  decide +kernel
def t40799 : CertTree := (.conflictDup 5 7 9 11)
theorem t40799_ok : checkTreeNode 12 85 9 [4,1,0,6,0,7,3,0,0,8,2] [] [] t40799 = true := by
  decide +kernel
def t40798 : CertTree := (.branch false t75707 [(2,t75708),(4,t75709),(7,t75710),(9,t75711)])
theorem t40798_ok : checkTreeNode 12 85 9 [4,1,0,6,0,7,3,0,8,0,2] [] [] t40798 = true := by
  dsimp only [t40798, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t75707_ok,t75708_ok,t75709_ok,t75710_ok,t75711_ok]
  decide +kernel
def t40797 : CertTree := (.dual 10000 [(122,p 0x175cb4a05a4e2d262241483c718830c2),(488,p 0x175cb4a05a4e25262239482c518820c2),(731,p 0xbae4a5025271e314824418820c2),(976,p 0x5a94)] [])
theorem t40797_ok : checkTreeNode 12 85 9 [4,1,0,6,0,7,3,8,0,0,2] [] [] t40797 = true := by
  decide +kernel
def t40796 : CertTree := (.dual 9998 [(714,p 0x175d72d0712830941442083c718830c2),(715,p 0xba64210),(1428,p 0x2e4a52)] [])
theorem t40796_ok : checkTreeNode 12 85 9 [4,1,0,6,8,7,3,0,0,0,2] [] [] t40796 = true := by
  decide +kernel
def t40795 : CertTree := (.dual 10000 [(714,p 0x2eba64a0e21061e3148),(715,p 0x2eba6420e21061a2948),(714,p 0x175d121071a2948),(714,p 0x174d121071a2948),(714,p 0x264210)] [])
theorem t40795_ok : checkTreeNode 12 85 9 [4,1,8,6,0,7,3,0,0,0,2] [] [] t40795 = true := by
  decide +kernel
def t40794 : CertTree := (.dual 48 [(2,p 0x2ebae5a0e250622394834518828c2),(1,p 0x2ebae4a0e21061e31482c418820c2),(2,p 0x2ebae420e21061e314824418820c2),(3,p 0x175d121071a29481c318818c2),(1,p 0x16a508420294a)] [])
theorem t40794_ok : checkTreeNode 12 85 9 [4,1,0,6,0,7,3,0,0,0,2] [8] [] t40794 = true := by
  decide +kernel
def t40793 : CertTree := (.branch false t75702 [(2,t75703),(5,t75704),(7,t75705),(8,t75706)])
theorem t40793_ok : checkTreeNode 12 85 9 [4,1,0,6,7,0,3,0,0,8,2] [] [] t40793 = true := by
  dsimp only [t40793, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t75702_ok,t75703_ok,t75704_ok,t75705_ok,t75706_ok]
  decide +kernel
def t40792 : CertTree := (.branch false t75697 [(2,t75698),(5,t75699),(7,t75700),(9,t75701)])
theorem t40792_ok : checkTreeNode 12 85 9 [4,1,0,6,7,0,3,0,8,0,2] [] [] t40792 = true := by
  dsimp only [t40792, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t75697_ok,t75698_ok,t75699_ok,t75700_ok,t75701_ok]
  decide +kernel
def t40791 : CertTree := (.dual 10000 [(635,p 0x175cb4a05a4e4c831441882c518828c2),(159,p 0x175cb4a05a4e44831439882c518828c2),(158,p 0x175cb4a04a4e44831439882c518828c2),(159,p 0x175cb4a04a4e44731439882c518828c2)] [])
theorem t40791_ok : checkTreeNode 12 85 9 [4,1,0,6,7,0,3,8,0,0,2] [] [] t40791 = true := by
  decide +kernel
def t40790 : CertTree := (.dual 9998 [(714,p 0x175d72d0712830941442083c718830c2),(715,p 0xba64210),(1428,p 0x2e4a52)] [])
theorem t40790_ok : checkTreeNode 12 85 9 [4,1,0,6,7,8,3,0,0,0,2] [] [] t40790 = true := by
  decide +kernel
def t40789 : CertTree := (.conflictDup 0 3 3 5)
theorem t40789_ok : checkTreeNode 12 85 9 [4,1,8,6,7,0,3,0,0,0,2] [] [] t40789 = true := by
  decide +kernel
def t40788 : CertTree := (.dual 48 [(2,p 0x2ebae5a0e4c8314398834518828c2),(1,p 0x2ebae4a0e44731431882c418820c2),(2,p 0x2ebae420e447314318824418820c2),(3,p 0x175d121071e318a1c318818c2),(1,p 0x16a508420318c)] [])
theorem t40788_ok : checkTreeNode 12 85 9 [4,1,0,6,7,0,3,0,0,0,2] [8] [] t40788 = true := by
  decide +kernel
def t20047 : CertTree := (.branch false t40806 [(2,t40807),(4,t40808),(5,t40809),(7,t40810),(8,t40811)])
theorem t20047_ok : checkTreeNode 12 85 8 [4,1,0,6,0,0,3,0,0,7,2] [] [] t20047 = true := by
  dsimp only [t20047, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t40806_ok,t40807_ok,t40808_ok,t40809_ok,t40810_ok,t40811_ok]
  decide +kernel
def t20046 : CertTree := (.branch false t40800 [(2,t40801),(4,t40802),(5,t40803),(7,t40804),(9,t40805)])
theorem t20046_ok : checkTreeNode 12 85 8 [4,1,0,6,0,0,3,0,7,0,2] [] [] t20046 = true := by
  dsimp only [t20046, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t40800_ok,t40801_ok,t40802_ok,t40803_ok,t40804_ok,t40805_ok]
  decide +kernel
def t20045 : CertTree := (.dual 20 [(2,p 0x2eb96940b49c9a239482c518828c2),(1,p 0x5a941cc60e18c4)] [])
theorem t20045_ok : checkTreeNode 12 85 8 [4,1,0,6,0,0,3,7,0,0,2] [] [] t20045 = true := by
  decide +kernel
def t20044 : CertTree := (.branch false t40794 [(2,t40795),(4,t40796),(7,t40797),(8,t40798),(9,t40799)])
theorem t20044_ok : checkTreeNode 12 85 8 [4,1,0,6,0,7,3,0,0,0,2] [] [] t20044 = true := by
  dsimp only [t20044, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t40794_ok,t40795_ok,t40796_ok,t40797_ok,t40798_ok,t40799_ok]
  decide +kernel
def t20043 : CertTree := (.branch false t40788 [(2,t40789),(5,t40790),(7,t40791),(8,t40792),(9,t40793)])
theorem t20043_ok : checkTreeNode 12 85 8 [4,1,0,6,7,0,3,0,0,0,2] [] [] t20043 = true := by
  dsimp only [t20043, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t40788_ok,t40789_ok,t40790_ok,t40791_ok,t40792_ok,t40793_ok]
  decide +kernel
def t20042 : CertTree := (.dual 48 [(2,p 0x2ebae5a0e4d11ca40c51852882942),(1,p 0xbaeb9283913c62902946),(2,p 0x5d75c841c89e3148),(3,p 0x5d744841c79a2948),(1,p 0x5a9421081a294a)] [])
theorem t20042_ok : checkTreeNode 12 85 8 [4,1,7,6,0,0,3,0,0,0,2] [] [] t20042 = true := by
  decide +kernel
def t20041 : CertTree := (.dual 48 [(2,p 0x5d75cb41c9a2394834518828c2),(1,p 0x5d75c941c89e31482c418820c2),(2,p 0x5d75c841c89e314824418820c2),(3,p 0x5d744841c79a29481c318818c2),(1,p 0x5a9421081a294a)] [])
theorem t20041_ok : checkTreeNode 12 85 8 [4,1,0,6,0,0,3,0,0,0,2] [7] [] t20041 = true := by
  decide +kernel
def t9140 : CertTree := (.branch false t20041 [(2,t20042),(4,t20043),(5,t20044),(7,t20045),(8,t20046),(9,t20047)])
theorem t9140_ok : checkTreeNode 12 85 7 [4,1,0,6,0,0,3,0,0,0,2] [] [] t9140 = true := by
  dsimp only [t9140, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t20041_ok,t20042_ok,t20043_ok,t20044_ok,t20045_ok,t20046_ok,t20047_ok]
  decide +kernel
end Pure12L85
