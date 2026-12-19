import Pure12L85C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000

namespace Pure12L85
open LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge
open LeapsInBounds.Golomb
def t208764 : CertTree := (.dual 2 [(1,p 0x20c6)] [])
theorem t208764_ok : checkTreeNode 12 85 16 [1,9,0,3,8,5,15,7,12,2,4] [] [] t208764 = true := by
  decide +kernel
def t208763 : CertTree := (.conflictDup 2 4 8 11)
theorem t208763_ok : checkTreeNode 12 85 16 [1,9,15,3,8,5,0,7,12,2,4] [] [] t208763 = true := by
  decide +kernel
def t208762 : CertTree := (.dual 48 [(2,p 0xb92730839439c834518828c2),(1,p 0x4c839839ca2c418820c2),(2,p 0x44839839ca24418820c2),(3,p 0x2239cc1c318818c2),(1,p 0x39ce)] [])
theorem t208762_ok : checkTreeNode 12 85 16 [1,9,0,3,8,5,0,7,12,2,4] [15] [] t208762 = true := by
  decide +kernel
def t203307 : CertTree := (.branch false t208762 [(2,t208763),(6,t208764)])
theorem t203307_ok : checkTreeNode 12 85 15 [1,9,0,3,8,5,0,7,12,2,4] [] [] t203307 = true := by
  dsimp only [t203307, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t208762_ok,t208763_ok,t208764_ok]
  decide +kernel
def t190553 : CertTree := (.advance 8 10 t203307)
theorem t190553_ok : checkTreeNode 12 85 14 [1,9,0,3,8,5,0,7,12,2,4] [] [] t190553 = true := by
  dsimp only [t190553, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t203307_ok]
  decide +kernel
def t190552 : CertTree := (.conflictDup 3 6 7 10)
theorem t190552_ok : checkTreeNode 12 85 14 [1,7,0,3,13,5,12,10,9,2,4] [] [] t190552 = true := by
  decide +kernel
def t190551 : CertTree := (.conflictDup 0 3 7 10)
theorem t190551_ok : checkTreeNode 12 85 14 [1,7,13,3,0,5,12,10,9,2,4] [] [] t190551 = true := by
  decide +kernel
def t190550 : CertTree := (.dual 48 [(2,p 0x22394834518828c2),(1,p 0x1e31482c418820c2),(2,p 0x1e314824418820c2),(3,p 0x1a29481c318818c2),(1,p 0x294a)] [])
theorem t190550_ok : checkTreeNode 12 85 14 [1,7,0,3,0,5,12,10,9,2,4] [13] [] t190550 = true := by
  decide +kernel
def t190549 : CertTree := (.conflictDup 3 5 8 11)
theorem t190549_ok : checkTreeNode 12 85 14 [1,7,0,3,13,5,9,11,10,2,4] [] [] t190549 = true := by
  decide +kernel
def t190548 : CertTree := (.conflictDup 2 4 8 11)
theorem t190548_ok : checkTreeNode 12 85 14 [1,7,13,3,0,5,9,11,10,2,4] [] [] t190548 = true := by
  decide +kernel
def t190547 : CertTree := (.dual 48 [(2,p 0x22394834518828c2),(1,p 0x1e31482c418820c2),(2,p 0x1e314824418820c2),(3,p 0x1a29481c318818c2),(1,p 0x294a)] [])
theorem t190547_ok : checkTreeNode 12 85 14 [1,7,0,3,0,5,9,11,10,2,4] [13] [] t190547 = true := by
  decide +kernel
def t190546 : CertTree := (.conflictDup 4 7 7 10)
theorem t190546_ok : checkTreeNode 12 85 14 [1,7,0,3,9,5,11,10,13,2,4] [] [] t190546 = true := by
  decide +kernel
def t190545 : CertTree := (.conflictDup 0 3 6 8)
theorem t190545_ok : checkTreeNode 12 85 14 [1,7,13,3,9,5,11,10,0,2,4] [] [] t190545 = true := by
  decide +kernel
def t190544 : CertTree := (.dual 48 [(2,p 0xb96940b49c4a4c34518828c2),(1,p 0x5cb4a04a4e2c418820c2),(2,p 0x2e5a5024418820c2),(3,p 0x5a521c318818c2)] [])
theorem t190544_ok : checkTreeNode 12 85 14 [1,7,0,3,9,5,11,10,0,2,4] [13] [] t190544 = true := by
  decide +kernel
def t190543 : CertTree := (.conflictDup 5 7 8 10)
theorem t190543_ok : checkTreeNode 12 85 14 [1,7,0,3,9,5,10,11,13,2,4] [] [] t190543 = true := by
  decide +kernel
def t190542 : CertTree := (.conflictDup 0 3 6 8)
theorem t190542_ok : checkTreeNode 12 85 14 [1,7,13,3,9,5,10,11,0,2,4] [] [] t190542 = true := by
  decide +kernel
def t190541 : CertTree := (.dual 48 [(2,p 0xb96940b49c4a4c34518828c2),(1,p 0x5cb4a04a4e2c418820c2),(2,p 0x2e5a5024418820c2),(3,p 0x5a521c318818c2)] [])
theorem t190541_ok : checkTreeNode 12 85 14 [1,7,0,3,9,5,10,11,0,2,4] [13] [] t190541 = true := by
  decide +kernel
def t165254 : CertTree := (.advance 4 6 t190553)
theorem t165254_ok : checkTreeNode 12 85 13 [1,9,0,3,8,5,0,7,12,2,4] [] [] t165254 = true := by
  dsimp only [t165254, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t190553_ok]
  decide +kernel
def t165253 : CertTree := (.dual 12 [(1,p 0xb96940b49c5a4c34618830c2)] [])
theorem t165253_ok : checkTreeNode 12 85 13 [1,9,0,3,8,5,12,7,0,2,4] [] [] t165253 = true := by
  decide +kernel
def t165252 : CertTree := (.dual 48 [(2,p 0x5cb4a0b92730839439c8),(1,p 0x2e5a504c839839ca),(2,p 0x2e5a5044839839ca),(3,p 0x2d292239cc),(1,p 0x39ce)] [])
theorem t165252_ok : checkTreeNode 12 85 13 [1,9,12,3,8,5,0,7,0,2,4] [] [] t165252 = true := by
  decide +kernel
def t165251 : CertTree := (.dual 48 [(2,p 0x5cb4a0b92730839439c834518828c2),(1,p 0x2e5a504c839839ca2c418820c2),(2,p 0x2e5a5044839839ca24418820c2),(3,p 0x2d292239cc1c318818c2),(1,p 0x39ce)] [])
theorem t165251_ok : checkTreeNode 12 85 13 [1,9,0,3,8,5,0,7,0,2,4] [12] [] t165251 = true := by
  decide +kernel
def t165250 : CertTree := (.branch false t190550 [(2,t190551),(4,t190552)])
theorem t165250_ok : checkTreeNode 12 85 13 [1,7,0,3,0,5,12,10,9,2,4] [] [] t165250 = true := by
  dsimp only [t165250, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t190550_ok,t190551_ok,t190552_ok]
  decide +kernel
def t165249 : CertTree := (.conflictDup 3 5 8 11)
theorem t165249_ok : checkTreeNode 12 85 13 [1,7,0,3,12,5,0,10,9,2,4] [] [] t165249 = true := by
  decide +kernel
def t165248 : CertTree := (.conflictDup 2 4 8 11)
theorem t165248_ok : checkTreeNode 12 85 13 [1,7,12,3,0,5,0,10,9,2,4] [] [] t165248 = true := by
  decide +kernel
def t165247 : CertTree := (.dual 48 [(2,p 0x1724e622394834518828c2),(1,p 0x1320e61e31482c418820c2),(2,p 0x1120e61e314824418820c2),(3,p 0x111ce61a29481c318818c2),(1,p 0x739c294a)] [])
theorem t165247_ok : checkTreeNode 12 85 13 [1,7,0,3,0,5,0,10,9,2,4] [12] [] t165247 = true := by
  decide +kernel
def t165246 : CertTree := (.conflictDup 4 6 8 11)
theorem t165246_ok : checkTreeNode 12 85 13 [1,7,0,3,12,5,10,9,11,2,4] [] [] t165246 = true := by
  decide +kernel
def t165245 : CertTree := (.conflictDup 1 4 7 10)
theorem t165245_ok : checkTreeNode 12 85 13 [1,7,12,3,0,5,10,9,11,2,4] [] [] t165245 = true := by
  decide +kernel
def t165244 : CertTree := (.dual 48 [(2,p 0x22394834518828c2),(1,p 0x1e31482c418820c2),(2,p 0x1e314824418820c2),(3,p 0x1a29481c318818c2),(1,p 0x294a)] [])
theorem t165244_ok : checkTreeNode 12 85 13 [1,7,0,3,0,5,10,9,11,2,4] [12] [] t165244 = true := by
  decide +kernel
def t165243 : CertTree := (.conflictDup 3 6 8 11)
theorem t165243_ok : checkTreeNode 12 85 13 [1,7,0,3,10,5,11,9,12,2,4] [] [] t165243 = true := by
  decide +kernel
def t165242 : CertTree := (.conflictDup 0 3 6 8)
theorem t165242_ok : checkTreeNode 12 85 13 [1,7,12,3,10,5,11,9,0,2,4] [] [] t165242 = true := by
  decide +kernel
def t165241 : CertTree := (.dual 48 [(2,p 0xb96940b49c4a4c34518828c2),(1,p 0x5cb4a04a4e2c418820c2),(2,p 0x2e5a5024418820c2),(3,p 0x5a521c318818c2)] [])
theorem t165241_ok : checkTreeNode 12 85 13 [1,7,0,3,10,5,11,9,0,2,4] [12] [] t165241 = true := by
  decide +kernel
def t165240 : CertTree := (.branch false t190547 [(2,t190548),(4,t190549)])
theorem t165240_ok : checkTreeNode 12 85 13 [1,7,0,3,0,5,9,11,10,2,4] [] [] t165240 = true := by
  dsimp only [t165240, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t190547_ok,t190548_ok,t190549_ok]
  decide +kernel
def t165239 : CertTree := (.conflictDup 4 6 8 11)
theorem t165239_ok : checkTreeNode 12 85 13 [1,7,0,3,12,5,9,10,11,2,4] [] [] t165239 = true := by
  decide +kernel
def t165238 : CertTree := (.conflictDup 0 4 7 10)
theorem t165238_ok : checkTreeNode 12 85 13 [1,7,12,3,0,5,9,10,11,2,4] [] [] t165238 = true := by
  decide +kernel
def t165237 : CertTree := (.dual 48 [(2,p 0x22394834518828c2),(1,p 0x1e31482c418820c2),(2,p 0x1e314824418820c2),(3,p 0x1a29481c318818c2),(1,p 0x294a)] [])
theorem t165237_ok : checkTreeNode 12 85 13 [1,7,0,3,0,5,9,10,11,2,4] [12] [] t165237 = true := by
  decide +kernel
def t165236 : CertTree := (.conflictDup 3 6 8 11)
theorem t165236_ok : checkTreeNode 12 85 13 [1,7,0,3,10,5,9,11,12,2,4] [] [] t165236 = true := by
  decide +kernel
def t165235 : CertTree := (.conflictDup 0 3 6 8)
theorem t165235_ok : checkTreeNode 12 85 13 [1,7,12,3,10,5,9,11,0,2,4] [] [] t165235 = true := by
  decide +kernel
def t165234 : CertTree := (.dual 48 [(2,p 0xb96940b49c4a4c34518828c2),(1,p 0x5cb4a04a4e2c418820c2),(2,p 0x2e5a5024418820c2),(3,p 0x5a521c318818c2)] [])
theorem t165234_ok : checkTreeNode 12 85 13 [1,7,0,3,10,5,9,11,0,2,4] [12] [] t165234 = true := by
  decide +kernel
def t165233 : CertTree := (.branch false t190544 [(2,t190545),(8,t190546)])
theorem t165233_ok : checkTreeNode 12 85 13 [1,7,0,3,9,5,11,10,0,2,4] [] [] t165233 = true := by
  dsimp only [t165233, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t190544_ok,t190545_ok,t190546_ok]
  decide +kernel
def t165232 : CertTree := (.branch false t190541 [(2,t190542),(8,t190543)])
theorem t165232_ok : checkTreeNode 12 85 13 [1,7,0,3,9,5,10,11,0,2,4] [] [] t165232 = true := by
  dsimp only [t165232, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t190541_ok,t190542_ok,t190543_ok]
  decide +kernel
def t128549 : CertTree := (.conflictDup 5 7 8 10)
theorem t128549_ok : checkTreeNode 12 85 12 [1,9,0,3,0,5,8,7,11,2,4] [] [] t128549 = true := by
  decide +kernel
def t128548 : CertTree := (.dual 23 [(1,p 0xb96940b49c5a4c3c618830c2),(1,p 0xb96940b49c524c34518828c2)] [])
theorem t128548_ok : checkTreeNode 12 85 12 [1,9,0,3,11,5,8,7,0,2,4] [] [] t128548 = true := by
  decide +kernel
def t128547 : CertTree := (.conflictDup 1 3 5 8)
theorem t128547_ok : checkTreeNode 12 85 12 [1,9,11,3,0,5,8,7,0,2,4] [] [] t128547 = true := by
  decide +kernel
def t128546 : CertTree := (.dual 48 [(2,p 0x5cb4a05a4e252622394834518828c2),(1,p 0x2e5a5025271e31482c418820c2),(2,p 0x172d281e314824418820c2),(3,p 0x2d291a29481c318818c2),(1,p 0x294a)] [])
theorem t128546_ok : checkTreeNode 12 85 12 [1,9,0,3,0,5,8,7,0,2,4] [11] [] t128546 = true := by
  decide +kernel
def t128545 : CertTree := (.branch false t165251 [(2,t165252),(6,t165253),(8,t165254)])
theorem t128545_ok : checkTreeNode 12 85 12 [1,9,0,3,8,5,0,7,0,2,4] [] [] t128545 = true := by
  dsimp only [t128545, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t165251_ok,t165252_ok,t165253_ok,t165254_ok]
  decide +kernel
def t128544 : CertTree := (.conflictDup 5 7 8 11)
theorem t128544_ok : checkTreeNode 12 85 12 [1,8,0,3,0,5,11,7,10,2,4] [] [] t128544 = true := by
  decide +kernel
def t128543 : CertTree := (.conflictDup 4 6 8 11)
theorem t128543_ok : checkTreeNode 12 85 12 [1,8,0,3,11,5,0,7,10,2,4] [] [] t128543 = true := by
  decide +kernel
def t128542 : CertTree := (.conflictDup 0 4 7 11)
theorem t128542_ok : checkTreeNode 12 85 12 [1,8,11,3,0,5,0,7,10,2,4] [] [] t128542 = true := by
  decide +kernel
def t128541 : CertTree := (.dual 48 [(2,p 0x1724e622394834518828c2),(1,p 0x1320e61e31482c418820c2),(2,p 0x1120e61e314824418820c2),(3,p 0x111ce61a29481c318818c2),(1,p 0x739c294a)] [])
theorem t128541_ok : checkTreeNode 12 85 12 [1,8,0,3,0,5,0,7,10,2,4] [11] [] t128541 = true := by
  decide +kernel
def t128540 : CertTree := (.conflictDup 6 8 8 11)
theorem t128540_ok : checkTreeNode 12 85 12 [1,8,0,3,0,5,10,7,11,2,4] [] [] t128540 = true := by
  decide +kernel
def t128539 : CertTree := (.dual 23 [(1,p 0xb96940b49c5a4c3c618830c2),(1,p 0xb96940b49c524c34518828c2)] [])
theorem t128539_ok : checkTreeNode 12 85 12 [1,8,0,3,11,5,10,7,0,2,4] [] [] t128539 = true := by
  decide +kernel
def t128538 : CertTree := (.conflictDup 1 4 5 8)
theorem t128538_ok : checkTreeNode 12 85 12 [1,8,11,3,0,5,10,7,0,2,4] [] [] t128538 = true := by
  decide +kernel
def t128537 : CertTree := (.dual 48 [(2,p 0x5cb4a05a4e252622394834518828c2),(1,p 0x2e5a5025271e31482c418820c2),(2,p 0x172d281e314824418820c2),(3,p 0x2d291a29481c318818c2),(1,p 0x294a)] [])
theorem t128537_ok : checkTreeNode 12 85 12 [1,8,0,3,0,5,10,7,0,2,4] [11] [] t128537 = true := by
  decide +kernel
def t128536 : CertTree := (.conflictDup 3 5 8 10)
theorem t128536_ok : checkTreeNode 12 85 12 [1,8,0,3,10,5,0,7,11,2,4] [] [] t128536 = true := by
  decide +kernel
def t128535 : CertTree := (.conflictDup 3 6 6 8)
theorem t128535_ok : checkTreeNode 12 85 12 [1,8,0,3,10,5,11,7,0,2,4] [] [] t128535 = true := by
  decide +kernel
def t128534 : CertTree := (.dual 48 [(2,p 0x5cb4a0b92730839439c8),(1,p 0x2e5a504c839839ca),(2,p 0x2e5a5044839839ca),(3,p 0x2d292239cc),(1,p 0x39ce)] [])
theorem t128534_ok : checkTreeNode 12 85 12 [1,8,11,3,10,5,0,7,0,2,4] [] [] t128534 = true := by
  decide +kernel
def t128533 : CertTree := (.dual 48 [(2,p 0x5cb4a0b92730839439c834518828c2),(1,p 0x2e5a504c839839ca2c418820c2),(2,p 0x2e5a5044839839ca24418820c2),(3,p 0x2d292239cc1c318818c2),(1,p 0x39ce)] [])
theorem t128533_ok : checkTreeNode 12 85 12 [1,8,0,3,10,5,0,7,0,2,4] [11] [] t128533 = true := by
  decide +kernel
def t128532 : CertTree := (.dual 20 [(1,p 0x2241483c518828c2),(1,p 0x1e39482c418820c2)] [])
theorem t128532_ok : checkTreeNode 12 85 12 [1,9,0,3,0,5,7,8,11,2,4] [] [] t128532 = true := by
  decide +kernel
def t128531 : CertTree := (.dual 9998 [(556,p 0xb96940b49c5a4c3c618830c2),(277,p 0xb96940b49c5a4c34518828c2)] [])
theorem t128531_ok : checkTreeNode 12 85 12 [1,9,0,3,11,5,7,8,0,2,4] [] [] t128531 = true := by
  decide +kernel
def t128530 : CertTree := (.conflictDup 1 3 5 8)
theorem t128530_ok : checkTreeNode 12 85 12 [1,9,11,3,0,5,7,8,0,2,4] [] [] t128530 = true := by
  decide +kernel
def t128529 : CertTree := (.dual 48 [(2,p 0x5cb4a05a4e252622394834518828c2),(1,p 0x2e5a5025271e31482c418820c2),(2,p 0x172d281e314824418820c2),(3,p 0x2d291a29481c318818c2),(1,p 0x294a)] [])
theorem t128529_ok : checkTreeNode 12 85 12 [1,9,0,3,0,5,7,8,0,2,4] [11] [] t128529 = true := by
  decide +kernel
def t128528 : CertTree := (.conflictDup 6 8 8 11)
theorem t128528_ok : checkTreeNode 12 85 12 [1,8,0,3,0,5,7,10,11,2,4] [] [] t128528 = true := by
  decide +kernel
def t128527 : CertTree := (.dual 9998 [(556,p 0xb96940b49c5a4c3c618830c2),(277,p 0xb96940b49c5a4c34518828c2)] [])
theorem t128527_ok : checkTreeNode 12 85 12 [1,8,0,3,11,5,7,10,0,2,4] [] [] t128527 = true := by
  decide +kernel
def t128526 : CertTree := (.conflictDup 1 4 5 8)
theorem t128526_ok : checkTreeNode 12 85 12 [1,8,11,3,0,5,7,10,0,2,4] [] [] t128526 = true := by
  decide +kernel
def t128525 : CertTree := (.dual 48 [(2,p 0x5cb4a05a4e252622394834518828c2),(1,p 0x2e5a5025271e31482c418820c2),(2,p 0x172d281e314824418820c2),(3,p 0x2d291a29481c318818c2),(1,p 0x294a)] [])
theorem t128525_ok : checkTreeNode 12 85 12 [1,8,0,3,0,5,7,10,0,2,4] [11] [] t128525 = true := by
  decide +kernel
def t128524 : CertTree := (.conflictDup 3 5 8 10)
theorem t128524_ok : checkTreeNode 12 85 12 [1,8,0,3,10,5,7,0,11,2,4] [] [] t128524 = true := by
  decide +kernel
def t128523 : CertTree := (.conflictDup 3 6 6 8)
theorem t128523_ok : checkTreeNode 12 85 12 [1,8,0,3,10,5,7,11,0,2,4] [] [] t128523 = true := by
  decide +kernel
def t128522 : CertTree := (.conflictDup 1 4 4 7)
theorem t128522_ok : checkTreeNode 12 85 12 [1,8,11,3,10,5,7,0,0,2,4] [] [] t128522 = true := by
  decide +kernel
def t128521 : CertTree := (.dual 48 [(2,p 0x2eb968389418420a34518828c2),(1,p 0x175c941c420c2c418820c2),(2,p 0x175c841c420c24418820c2),(3,p 0xba2420e1c318818c2),(1,p 0x4210)] [])
theorem t128521_ok : checkTreeNode 12 85 12 [1,8,0,3,10,5,7,0,0,2,4] [11] [] t128521 = true := by
  decide +kernel
def t128520 : CertTree := (.conflictDup 2 4 8 10)
theorem t128520_ok : checkTreeNode 12 85 12 [1,8,10,3,0,5,7,0,11,2,4] [] [] t128520 = true := by
  decide +kernel
def t128519 : CertTree := (.conflictDup 1 3 6 8)
theorem t128519_ok : checkTreeNode 12 85 12 [1,8,10,3,0,5,7,11,0,2,4] [] [] t128519 = true := by
  decide +kernel
def t128518 : CertTree := (.conflictDup 0 3 3 6)
theorem t128518_ok : checkTreeNode 12 85 12 [1,8,10,3,11,5,7,0,0,2,4] [] [] t128518 = true := by
  decide +kernel
def t128517 : CertTree := (.dual 48 [(2,p 0x5d72d071283111ca40c51852882942),(1,p 0x175c941c420c3c62902946),(2,p 0xbae420e21061e3148),(3,p 0x5d121071a2948),(1,p 0x8420294a)] [])
theorem t128517_ok : checkTreeNode 12 85 12 [1,8,10,3,0,5,7,0,0,2,4] [11] [] t128517 = true := by
  decide +kernel
def t128516 : CertTree := (.branch false t165247 [(2,t165248),(4,t165249),(6,t165250)])
theorem t128516_ok : checkTreeNode 12 85 12 [1,7,0,3,0,5,0,10,9,2,4] [] [] t128516 = true := by
  dsimp only [t128516, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t165247_ok,t165248_ok,t165249_ok,t165250_ok]
  decide +kernel
def t128515 : CertTree := (.conflictDup 5 7 8 11)
theorem t128515_ok : checkTreeNode 12 85 12 [1,7,0,3,0,5,11,9,10,2,4] [] [] t128515 = true := by
  decide +kernel
def t128514 : CertTree := (.conflictDup 4 6 8 11)
theorem t128514_ok : checkTreeNode 12 85 12 [1,7,0,3,11,5,0,9,10,2,4] [] [] t128514 = true := by
  decide +kernel
def t128513 : CertTree := (.conflictDup 1 4 7 10)
theorem t128513_ok : checkTreeNode 12 85 12 [1,7,11,3,0,5,0,9,10,2,4] [] [] t128513 = true := by
  decide +kernel
def t128512 : CertTree := (.dual 48 [(2,p 0x1724e622394834518828c2),(1,p 0x1320e61e31482c418820c2),(2,p 0x1120e61e314824418820c2),(3,p 0x111ce61a29481c318818c2),(1,p 0x739c294a)] [])
theorem t128512_ok : checkTreeNode 12 85 12 [1,7,0,3,0,5,0,9,10,2,4] [11] [] t128512 = true := by
  decide +kernel
def t128511 : CertTree := (.branch false t165244 [(2,t165245),(4,t165246)])
theorem t128511_ok : checkTreeNode 12 85 12 [1,7,0,3,0,5,10,9,11,2,4] [] [] t128511 = true := by
  dsimp only [t128511, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t165244_ok,t165245_ok,t165246_ok]
  decide +kernel
def t128510 : CertTree := (.conflictDup 3 6 6 8)
theorem t128510_ok : checkTreeNode 12 85 12 [1,7,0,3,11,5,10,9,0,2,4] [] [] t128510 = true := by
  decide +kernel
def t128509 : CertTree := (.conflictDup 0 3 6 8)
theorem t128509_ok : checkTreeNode 12 85 12 [1,7,11,3,0,5,10,9,0,2,4] [] [] t128509 = true := by
  decide +kernel
def t128508 : CertTree := (.dual 48 [(2,p 0x5cb4a05a4e252622394834518828c2),(1,p 0x2e5a5025271e31482c418820c2),(2,p 0x172d281e314824418820c2),(3,p 0x2d291a29481c318818c2),(1,p 0x294a)] [])
theorem t128508_ok : checkTreeNode 12 85 12 [1,7,0,3,0,5,10,9,0,2,4] [11] [] t128508 = true := by
  decide +kernel
def t128507 : CertTree := (.conflictDup 3 5 8 10)
theorem t128507_ok : checkTreeNode 12 85 12 [1,7,0,3,10,5,0,9,11,2,4] [] [] t128507 = true := by
  decide +kernel
def t128506 : CertTree := (.branch false t165241 [(2,t165242),(8,t165243)])
theorem t128506_ok : checkTreeNode 12 85 12 [1,7,0,3,10,5,11,9,0,2,4] [] [] t128506 = true := by
  dsimp only [t128506, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t165241_ok,t165242_ok,t165243_ok]
  decide +kernel
def t128505 : CertTree := (.conflictDup 1 3 3 6)
theorem t128505_ok : checkTreeNode 12 85 12 [1,7,11,3,10,5,0,9,0,2,4] [] [] t128505 = true := by
  decide +kernel
def t128504 : CertTree := (.dual 48 [(2,p 0x5cb4a0b92730839439c834518828c2),(1,p 0x2e5a504c839839ca2c418820c2),(2,p 0x2e5a5044839839ca24418820c2),(3,p 0x2d292239cc1c318818c2),(1,p 0x39ce)] [])
theorem t128504_ok : checkTreeNode 12 85 12 [1,7,0,3,10,5,0,9,0,2,4] [11] [] t128504 = true := by
  decide +kernel
def t128503 : CertTree := (.advance 8 10 t165240)
theorem t128503_ok : checkTreeNode 12 85 12 [1,7,0,3,0,5,9,11,10,2,4] [] [] t128503 = true := by
  dsimp only [t128503, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t165240_ok]
  decide +kernel
def t128502 : CertTree := (.conflictDup 4 6 8 11)
theorem t128502_ok : checkTreeNode 12 85 12 [1,7,0,3,11,5,9,0,10,2,4] [] [] t128502 = true := by
  decide +kernel
def t128501 : CertTree := (.conflictDup 2 4 5 7)
theorem t128501_ok : checkTreeNode 12 85 12 [1,7,11,3,0,5,9,0,10,2,4] [] [] t128501 = true := by
  decide +kernel
def t128500 : CertTree := (.dual 48 [(2,p 0x2e5a0e250622394834518828c2),(1,p 0x2e4a0e21061e31482c418820c2),(2,p 0x2e420e21061e314824418820c2),(3,p 0x1121071a29481c318818c2),(1,p 0x8420294a)] [])
theorem t128500_ok : checkTreeNode 12 85 12 [1,7,0,3,0,5,9,0,10,2,4] [11] [] t128500 = true := by
  decide +kernel
def t128499 : CertTree := (.branch false t165237 [(2,t165238),(4,t165239)])
theorem t128499_ok : checkTreeNode 12 85 12 [1,7,0,3,0,5,9,10,11,2,4] [] [] t128499 = true := by
  dsimp only [t128499, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t165237_ok,t165238_ok,t165239_ok]
  decide +kernel
def t128498 : CertTree := (.conflictDup 3 6 6 8)
theorem t128498_ok : checkTreeNode 12 85 12 [1,7,0,3,11,5,9,10,0,2,4] [] [] t128498 = true := by
  decide +kernel
def t128497 : CertTree := (.conflictDup 0 3 6 8)
theorem t128497_ok : checkTreeNode 12 85 12 [1,7,11,3,0,5,9,10,0,2,4] [] [] t128497 = true := by
  decide +kernel
def t128496 : CertTree := (.dual 48 [(2,p 0x5cb4a05a4e252622394834518828c2),(1,p 0x2e5a5025271e31482c418820c2),(2,p 0x172d281e314824418820c2),(3,p 0x2d291a29481c318818c2),(1,p 0x294a)] [])
theorem t128496_ok : checkTreeNode 12 85 12 [1,7,0,3,0,5,9,10,0,2,4] [11] [] t128496 = true := by
  decide +kernel
def t128495 : CertTree := (.conflictDup 3 5 8 10)
theorem t128495_ok : checkTreeNode 12 85 12 [1,7,0,3,10,5,9,0,11,2,4] [] [] t128495 = true := by
  decide +kernel
def t128494 : CertTree := (.branch false t165234 [(2,t165235),(8,t165236)])
theorem t128494_ok : checkTreeNode 12 85 12 [1,7,0,3,10,5,9,11,0,2,4] [] [] t128494 = true := by
  dsimp only [t128494, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t165234_ok,t165235_ok,t165236_ok]
  decide +kernel
def t128493 : CertTree := (.conflictDup 2 4 5 7)
theorem t128493_ok : checkTreeNode 12 85 12 [1,7,11,3,10,5,9,0,0,2,4] [] [] t128493 = true := by
  decide +kernel
def t128492 : CertTree := (.dual 48 [(2,p 0x2eb968389418420a34518828c2),(1,p 0x175c941c420c2c418820c2),(2,p 0x175c841c420c24418820c2),(3,p 0xba2420e1c318818c2),(1,p 0x4210)] [])
theorem t128492_ok : checkTreeNode 12 85 12 [1,7,0,3,10,5,9,0,0,2,4] [11] [] t128492 = true := by
  decide +kernel
def t128491 : CertTree := (.conflictDup 3 6 8 11)
theorem t128491_ok : checkTreeNode 12 85 12 [1,7,0,3,9,5,0,10,11,2,4] [] [] t128491 = true := by
  decide +kernel
def t128490 : CertTree := (.advance 3 5 t165233)
theorem t128490_ok : checkTreeNode 12 85 12 [1,7,0,3,9,5,11,10,0,2,4] [] [] t128490 = true := by
  dsimp only [t128490, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t165233_ok]
  decide +kernel
def t128489 : CertTree := (.conflictDup 2 4 4 6)
theorem t128489_ok : checkTreeNode 12 85 12 [1,7,11,3,9,5,0,10,0,2,4] [] [] t128489 = true := by
  decide +kernel
def t128488 : CertTree := (.dual 48 [(2,p 0x5cb4a0b92730839439c834518828c2),(1,p 0x2e5a504c839839ca2c418820c2),(2,p 0x2e5a5044839839ca24418820c2),(3,p 0x2d292239cc1c318818c2),(1,p 0x39ce)] [])
theorem t128488_ok : checkTreeNode 12 85 12 [1,7,0,3,9,5,0,10,0,2,4] [11] [] t128488 = true := by
  decide +kernel
def t128487 : CertTree := (.conflictDup 3 6 8 11)
theorem t128487_ok : checkTreeNode 12 85 12 [1,7,0,3,9,5,10,0,11,2,4] [] [] t128487 = true := by
  decide +kernel
def t128486 : CertTree := (.advance 3 5 t165232)
theorem t128486_ok : checkTreeNode 12 85 12 [1,7,0,3,9,5,10,11,0,2,4] [] [] t128486 = true := by
  dsimp only [t128486, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t165232_ok]
  decide +kernel
def t128485 : CertTree := (.conflictDup 2 4 4 6)
theorem t128485_ok : checkTreeNode 12 85 12 [1,7,11,3,9,5,10,0,0,2,4] [] [] t128485 = true := by
  decide +kernel
def t128484 : CertTree := (.dual 48 [(2,p 0x2eb968389418420a34518828c2),(1,p 0x175c941c420c2c418820c2),(2,p 0x175c841c420c24418820c2),(3,p 0xba2420e1c318818c2),(1,p 0x4210)] [])
theorem t128484_ok : checkTreeNode 12 85 12 [1,7,0,3,9,5,10,0,0,2,4] [11] [] t128484 = true := by
  decide +kernel
def t91219 : CertTree := (.conflictDup 2 4 8 10)
theorem t91219_ok : checkTreeNode 12 85 11 [1,0,9,3,0,5,8,7,10,2,4] [] [] t91219 = true := by
  decide +kernel
def t91218 : CertTree := (.conflictDup 4 6 6 8)
theorem t91218_ok : checkTreeNode 12 85 11 [1,0,9,3,10,5,8,7,0,2,4] [] [] t91218 = true := by
  decide +kernel
def t91217 : CertTree := (.conflictDup 0 3 5 8)
theorem t91217_ok : checkTreeNode 12 85 11 [1,10,9,3,0,5,8,7,0,2,4] [] [] t91217 = true := by
  decide +kernel
def t91216 : CertTree := (.dual 48 [(2,p 0x5cb4a05a4e252622394818a3162882),(1,p 0x2e5a5025271e314814a3122082),(2,p 0xb96940f18a4122082),(3,p 0x16948d14a40e1882),(1,p 0x14a50a1082)] [])
theorem t91216_ok : checkTreeNode 12 85 11 [1,0,9,3,0,5,8,7,0,2,4] [10] [] t91216 = true := by
  decide +kernel
def t91215 : CertTree := (.branch false t128546 [(2,t128547),(4,t128548),(8,t128549)])
theorem t91215_ok : checkTreeNode 12 85 11 [1,9,0,3,0,5,8,7,0,2,4] [] [] t91215 = true := by
  dsimp only [t91215, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t128546_ok,t128547_ok,t128548_ok,t128549_ok]
  decide +kernel
def t91214 : CertTree := (.advance 3 5 t128545)
theorem t91214_ok : checkTreeNode 12 85 11 [1,9,0,3,8,5,0,7,0,2,4] [] [] t91214 = true := by
  dsimp only [t91214, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t128545_ok]
  decide +kernel
def t91213 : CertTree := (.conflictDup 6 8 8 11)
theorem t91213_ok : checkTreeNode 12 85 11 [1,0,8,3,0,5,9,7,10,2,4] [] [] t91213 = true := by
  decide +kernel
def t91212 : CertTree := (.conflictDup 2 5 5 8)
theorem t91212_ok : checkTreeNode 12 85 11 [1,0,8,3,10,5,9,7,0,2,4] [] [] t91212 = true := by
  decide +kernel
def t91211 : CertTree := (.conflictDup 1 4 5 8)
theorem t91211_ok : checkTreeNode 12 85 11 [1,10,8,3,0,5,9,7,0,2,4] [] [] t91211 = true := by
  decide +kernel
def t91210 : CertTree := (.dual 48 [(2,p 0x5cb4a05a4e252622394818a3162882),(1,p 0x2e5a5025271e314814a3122082),(2,p 0xb96940f18a4122082),(3,p 0x16948d14a40e1882),(1,p 0x14a50a1082)] [])
theorem t91210_ok : checkTreeNode 12 85 11 [1,0,8,3,0,5,9,7,0,2,4] [10] [] t91210 = true := by
  decide +kernel
def t91209 : CertTree := (.branch false t128541 [(2,t128542),(4,t128543),(6,t128544)])
theorem t91209_ok : checkTreeNode 12 85 11 [1,8,0,3,0,5,0,7,10,2,4] [] [] t91209 = true := by
  dsimp only [t91209, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t128541_ok,t128542_ok,t128543_ok,t128544_ok]
  decide +kernel
def t91208 : CertTree := (.branch false t128537 [(2,t128538),(4,t128539),(8,t128540)])
theorem t91208_ok : checkTreeNode 12 85 11 [1,8,0,3,0,5,10,7,0,2,4] [] [] t91208 = true := by
  dsimp only [t91208, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t128537_ok,t128538_ok,t128539_ok,t128540_ok]
  decide +kernel
def t91207 : CertTree := (.branch false t128533 [(2,t128534),(6,t128535),(8,t128536)])
theorem t91207_ok : checkTreeNode 12 85 11 [1,8,0,3,10,5,0,7,0,2,4] [] [] t91207 = true := by
  dsimp only [t91207, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t128533_ok,t128534_ok,t128535_ok,t128536_ok]
  decide +kernel
def t91206 : CertTree := (.dual 5 [(1,p 0x1729282241cc3462902946)] [])
theorem t91206_ok : checkTreeNode 12 85 11 [1,8,10,3,0,5,0,7,0,2,4] [] [] t91206 = true := by
  decide +kernel
def t91205 : CertTree := (.dual 48 [(2,p 0xb96941724e622394834518828c2),(1,p 0xb96941320e61e31482c418820c2),(2,p 0xb96941120e61e314824418820c2),(3,p 0x1694911ce61a29481c318818c2),(1,p 0x739c294a)] [])
theorem t91205_ok : checkTreeNode 12 85 11 [1,8,0,3,0,5,0,7,0,2,4] [10] [] t91205 = true := by
  decide +kernel
def t91204 : CertTree := (.branch false t128529 [(2,t128530),(4,t128531),(8,t128532)])
theorem t91204_ok : checkTreeNode 12 85 11 [1,9,0,3,0,5,7,8,0,2,4] [] [] t91204 = true := by
  dsimp only [t91204, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t128529_ok,t128530_ok,t128531_ok,t128532_ok]
  decide +kernel
def t91203 : CertTree := (.conflictDup 6 8 8 11)
theorem t91203_ok : checkTreeNode 12 85 11 [1,0,8,3,0,5,7,9,10,2,4] [] [] t91203 = true := by
  decide +kernel
def t91202 : CertTree := (.conflictDup 2 5 5 8)
theorem t91202_ok : checkTreeNode 12 85 11 [1,0,8,3,10,5,7,9,0,2,4] [] [] t91202 = true := by
  decide +kernel
def t91201 : CertTree := (.conflictDup 1 4 5 8)
theorem t91201_ok : checkTreeNode 12 85 11 [1,10,8,3,0,5,7,9,0,2,4] [] [] t91201 = true := by
  decide +kernel
def t91200 : CertTree := (.dual 48 [(2,p 0x5cb4a05a4e252622394818a3162882),(1,p 0x2e5a5025271e314814a3122082),(2,p 0xb96940f18a4122082),(3,p 0x16948d14a40e1882),(1,p 0x14a50a1082)] [])
theorem t91200_ok : checkTreeNode 12 85 11 [1,0,8,3,0,5,7,9,0,2,4] [10] [] t91200 = true := by
  decide +kernel
def t91199 : CertTree := (.conflictDup 5 7 8 10)
theorem t91199_ok : checkTreeNode 12 85 11 [1,8,0,3,0,5,7,0,10,2,4] [] [] t91199 = true := by
  decide +kernel
def t91198 : CertTree := (.branch false t128525 [(2,t128526),(4,t128527),(8,t128528)])
theorem t91198_ok : checkTreeNode 12 85 11 [1,8,0,3,0,5,7,10,0,2,4] [] [] t91198 = true := by
  dsimp only [t91198, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t128525_ok,t128526_ok,t128527_ok,t128528_ok]
  decide +kernel
def t91197 : CertTree := (.branch false t128521 [(2,t128522),(7,t128523),(8,t128524)])
theorem t91197_ok : checkTreeNode 12 85 11 [1,8,0,3,10,5,7,0,0,2,4] [] [] t91197 = true := by
  dsimp only [t91197, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t128521_ok,t128522_ok,t128523_ok,t128524_ok]
  decide +kernel
def t91196 : CertTree := (.branch false t128517 [(4,t128518),(7,t128519),(8,t128520)])
theorem t91196_ok : checkTreeNode 12 85 11 [1,8,10,3,0,5,7,0,0,2,4] [] [] t91196 = true := by
  dsimp only [t91196, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t128517_ok,t128518_ok,t128519_ok,t128520_ok]
  decide +kernel
def t91195 : CertTree := (.dual 48 [(2,p 0xbae5a0e250622394834518828c2),(1,p 0xbae4a0e21061e31482c418820c2),(2,p 0xbae420e21061e314824418820c2),(3,p 0x5d121071a29481c318818c2),(1,p 0x8420294a)] [])
theorem t91195_ok : checkTreeNode 12 85 11 [1,8,0,3,0,5,7,0,0,2,4] [10] [] t91195 = true := by
  decide +kernel
def t91194 : CertTree := (.advance 8 10 t128516)
theorem t91194_ok : checkTreeNode 12 85 11 [1,7,0,3,0,5,0,10,9,2,4] [] [] t91194 = true := by
  dsimp only [t91194, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t128516_ok]
  decide +kernel
def t91193 : CertTree := (.conflictDup 5 7 8 11)
theorem t91193_ok : checkTreeNode 12 85 11 [1,7,0,3,0,5,10,0,9,2,4] [] [] t91193 = true := by
  decide +kernel
def t91192 : CertTree := (.conflictDup 4 6 8 11)
theorem t91192_ok : checkTreeNode 12 85 11 [1,7,0,3,10,5,0,0,9,2,4] [] [] t91192 = true := by
  decide +kernel
def t91191 : CertTree := (.dual 10001 [(1667,p 0x55120e61a3148),(1666,p 0x113c7398314a)] [])
theorem t91191_ok : checkTreeNode 12 85 11 [1,7,10,3,0,5,0,0,9,2,4] [] [] t91191 = true := by
  decide +kernel
def t91190 : CertTree := (.dual 48 [(2,p 0x5d724e622394834518828c2),(1,p 0x5d320e61e31482c418820c2),(2,p 0x5d120e61e314824418820c2),(3,p 0x4511ce61a29481c318818c2),(1,p 0x44739c294a)] [])
theorem t91190_ok : checkTreeNode 12 85 11 [1,7,0,3,0,5,0,0,9,2,4] [10] [] t91190 = true := by
  decide +kernel
def t91189 : CertTree := (.branch false t128512 [(2,t128513),(4,t128514),(6,t128515)])
theorem t91189_ok : checkTreeNode 12 85 11 [1,7,0,3,0,5,0,9,10,2,4] [] [] t91189 = true := by
  dsimp only [t91189, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t128512_ok,t128513_ok,t128514_ok,t128515_ok]
  decide +kernel
def t91188 : CertTree := (.branch false t128508 [(2,t128509),(4,t128510),(8,t128511)])
theorem t91188_ok : checkTreeNode 12 85 11 [1,7,0,3,0,5,10,9,0,2,4] [] [] t91188 = true := by
  dsimp only [t91188, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t128508_ok,t128509_ok,t128510_ok,t128511_ok]
  decide +kernel
def t91187 : CertTree := (.branch false t128504 [(2,t128505),(6,t128506),(8,t128507)])
theorem t91187_ok : checkTreeNode 12 85 11 [1,7,0,3,10,5,0,9,0,2,4] [] [] t91187 = true := by
  dsimp only [t91187, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t128504_ok,t128505_ok,t128506_ok,t128507_ok]
  decide +kernel
def t91186 : CertTree := (.dual 5 [(1,p 0x1729282241cc3462902946)] [])
theorem t91186_ok : checkTreeNode 12 85 11 [1,7,10,3,0,5,0,9,0,2,4] [] [] t91186 = true := by
  decide +kernel
def t91185 : CertTree := (.dual 48 [(2,p 0xb96941724e622394834518828c2),(1,p 0xb96941320e61e31482c418820c2),(2,p 0xb96941120e61e314824418820c2),(3,p 0x1694911ce61a29481c318818c2),(1,p 0x739c294a)] [])
theorem t91185_ok : checkTreeNode 12 85 11 [1,7,0,3,0,5,0,9,0,2,4] [10] [] t91185 = true := by
  decide +kernel
def t91184 : CertTree := (.branch false t128500 [(2,t128501),(4,t128502),(7,t128503)])
theorem t91184_ok : checkTreeNode 12 85 11 [1,7,0,3,0,5,9,0,10,2,4] [] [] t91184 = true := by
  dsimp only [t91184, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t128500_ok,t128501_ok,t128502_ok,t128503_ok]
  decide +kernel
def t91183 : CertTree := (.branch false t128496 [(2,t128497),(4,t128498),(8,t128499)])
theorem t91183_ok : checkTreeNode 12 85 11 [1,7,0,3,0,5,9,10,0,2,4] [] [] t91183 = true := by
  dsimp only [t91183, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t128496_ok,t128497_ok,t128498_ok,t128499_ok]
  decide +kernel
def t91182 : CertTree := (.branch false t128492 [(2,t128493),(7,t128494),(8,t128495)])
theorem t91182_ok : checkTreeNode 12 85 11 [1,7,0,3,10,5,9,0,0,2,4] [] [] t91182 = true := by
  dsimp only [t91182, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t128492_ok,t128493_ok,t128494_ok,t128495_ok]
  decide +kernel
def t91181 : CertTree := (.dual 8 [(1,p 0xbaa420e21061a3148),(1,p 0xba2420e21061a3148)] [])
theorem t91181_ok : checkTreeNode 12 85 11 [1,7,10,3,0,5,9,0,0,2,4] [] [] t91181 = true := by
  decide +kernel
def t91180 : CertTree := (.dual 48 [(2,p 0xbae5a0e250622394834518828c2),(1,p 0xbae4a0e21061e31482c418820c2),(2,p 0xbae420e21061e314824418820c2),(3,p 0x5d121071a29481c318818c2),(1,p 0x8420294a)] [])
theorem t91180_ok : checkTreeNode 12 85 11 [1,7,0,3,0,5,9,0,0,2,4] [10] [] t91180 = true := by
  decide +kernel
def t91179 : CertTree := (.conflictDup 3 5 8 10)
theorem t91179_ok : checkTreeNode 12 85 11 [1,7,0,3,9,5,0,0,10,2,4] [] [] t91179 = true := by
  decide +kernel
def t91178 : CertTree := (.branch false t128488 [(2,t128489),(6,t128490),(8,t128491)])
theorem t91178_ok : checkTreeNode 12 85 11 [1,7,0,3,9,5,0,10,0,2,4] [] [] t91178 = true := by
  dsimp only [t91178, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t128488_ok,t128489_ok,t128490_ok,t128491_ok]
  decide +kernel
def t91177 : CertTree := (.branch false t128484 [(2,t128485),(7,t128486),(8,t128487)])
theorem t91177_ok : checkTreeNode 12 85 11 [1,7,0,3,9,5,10,0,0,2,4] [] [] t91177 = true := by
  dsimp only [t91177, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t128484_ok,t128485_ok,t128486_ok,t128487_ok]
  decide +kernel
def t91176 : CertTree := (.conflictDup 1 3 3 6)
theorem t91176_ok : checkTreeNode 12 85 11 [1,7,10,3,9,5,0,0,0,2,4] [] [] t91176 = true := by
  decide +kernel
def t91175 : CertTree := (.dual 48 [(2,p 0xbaeb92730839439c834518828c2),(1,p 0x5d74c839839ca2c418820c2),(2,p 0x5d744839839ca24418820c2),(3,p 0x2e8a239cc1c318818c2),(1,p 0x2239ce)] [])
theorem t91175_ok : checkTreeNode 12 85 11 [1,7,0,3,9,5,0,0,0,2,4] [10] [] t91175 = true := by
  decide +kernel
def t54882 : CertTree := (.conflictDup 6 8 8 11)
theorem t54882_ok : checkTreeNode 12 85 10 [1,0,0,3,0,5,8,7,9,2,4] [] [] t54882 = true := by
  decide +kernel
def t54881 : CertTree := (.dual 33 [(1,p 0x5cb4a05a4e2d2614928949079e3882),(2,p 0xb94940949c5922082),(2,p 0xb4a448a1082)] [])
theorem t54881_ok : checkTreeNode 12 85 10 [1,0,0,3,9,5,8,7,0,2,4] [] [] t54881 = true := by
  decide +kernel
def t54880 : CertTree := (.branch false t91216 [(1,t91217),(4,t91218),(8,t91219)])
theorem t54880_ok : checkTreeNode 12 85 10 [1,0,9,3,0,5,8,7,0,2,4] [] [] t54880 = true := by
  dsimp only [t54880, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t91216_ok,t91217_ok,t91218_ok,t91219_ok]
  decide +kernel
def t54879 : CertTree := (.advance 0 2 t91215)
theorem t54879_ok : checkTreeNode 12 85 10 [1,9,0,3,0,5,8,7,0,2,4] [] [] t54879 = true := by
  dsimp only [t54879, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t91215_ok]
  decide +kernel
def t54878 : CertTree := (.dual 48 [(2,p 0xb96940b49c4a4c4472906962882),(1,p 0x5cb4a04a4e3c62905922082),(2,p 0x2e5a503c62904922082),(3,p 0x5a5234529038e1882),(1,p 0x14a50a1082)] [])
theorem t54878_ok : checkTreeNode 12 85 10 [1,0,0,3,0,5,8,7,0,2,4] [9] [] t54878 = true := by
  decide +kernel
def t54877 : CertTree := (.conflictDup 3 5 8 10)
theorem t54877_ok : checkTreeNode 12 85 10 [1,0,0,3,8,5,0,7,9,2,4] [] [] t54877 = true := by
  decide +kernel
def t54876 : CertTree := (.conflictDup 3 6 6 8)
theorem t54876_ok : checkTreeNode 12 85 10 [1,0,0,3,8,5,9,7,0,2,4] [] [] t54876 = true := by
  decide +kernel
def t54875 : CertTree := (.dual 48 [(2,p 0x2e5a505c939841ca1ce4162882),(1,p 0x172d282641cc1ce5122082),(2,p 0x172d282241cc1ce5122082),(3,p 0x1694911ce60e1882),(1,p 0x1ce70a1082)] [])
theorem t54875_ok : checkTreeNode 12 85 10 [1,0,9,3,8,5,0,7,0,2,4] [] [] t54875 = true := by
  decide +kernel
def t54874 : CertTree := (.advance 0 2 t91214)
theorem t54874_ok : checkTreeNode 12 85 10 [1,9,0,3,8,5,0,7,0,2,4] [] [] t54874 = true := by
  dsimp only [t54874, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t91214_ok]
  decide +kernel
def t54873 : CertTree := (.dual 48 [(2,p 0xb96941724e61072873906962882),(1,p 0x5cb4a099073073945922082),(2,p 0x5cb4a089073073944922082),(3,p 0x5a5244739838e1882),(1,p 0x1ce70a1082)] [])
theorem t54873_ok : checkTreeNode 12 85 10 [1,0,0,3,8,5,0,7,0,2,4] [9] [] t54873 = true := by
  decide +kernel
def t54872 : CertTree := (.conflictDup 2 4 8 10)
theorem t54872_ok : checkTreeNode 12 85 10 [1,0,8,3,0,5,0,7,9,2,4] [] [] t54872 = true := by
  decide +kernel
def t54871 : CertTree := (.branch false t91210 [(1,t91211),(4,t91212),(8,t91213)])
theorem t54871_ok : checkTreeNode 12 85 10 [1,0,8,3,0,5,9,7,0,2,4] [] [] t54871 = true := by
  dsimp only [t54871, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t91210_ok,t91211_ok,t91212_ok,t91213_ok]
  decide +kernel
def t54870 : CertTree := (.dual 48 [(2,p 0x2e5a505c939841ca1ce4162882),(1,p 0x172d282641cc1ce5122082),(2,p 0x172d282241cc1ce5122082),(3,p 0x1694911ce60e1882),(1,p 0x1ce70a1082)] [])
theorem t54870_ok : checkTreeNode 12 85 10 [1,0,8,3,9,5,0,7,0,2,4] [] [] t54870 = true := by
  decide +kernel
def t54869 : CertTree := (.dual 10003 [(278,p 0x5cb4a0b96731120a41051862883142),(1111,p 0x172d282241cc3462902946),(1111,p 0x39ce)] [])
theorem t54869_ok : checkTreeNode 12 85 10 [1,9,8,3,0,5,0,7,0,2,4] [] [] t54869 = true := by
  decide +kernel
def t54868 : CertTree := (.dual 48 [(2,p 0xb96941724e622394818a3162882),(1,p 0xb96941320e61e314814a3122082),(2,p 0x5cb4a0890730f18a4122082),(3,p 0xb4a488e730d14a40e1882),(1,p 0x39ce14a50a1082)] [])
theorem t54868_ok : checkTreeNode 12 85 10 [1,0,8,3,0,5,0,7,0,2,4] [9] [] t54868 = true := by
  decide +kernel
def t54867 : CertTree := (.branch false t91205 [(2,t91206),(4,t91207),(6,t91208),(8,t91209)])
theorem t54867_ok : checkTreeNode 12 85 10 [1,8,0,3,0,5,0,7,0,2,4] [] [] t54867 = true := by
  dsimp only [t54867, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t91205_ok,t91206_ok,t91207_ok,t91208_ok,t91209_ok]
  decide +kernel
def t54866 : CertTree := (.dual 48 [(2,p 0x4472906962882),(1,p 0x3c62905922082),(2,p 0x3c62904922082),(3,p 0x34529038e1882),(1,p 0x14a50a1082)] [])
theorem t54866_ok : checkTreeNode 12 85 10 [1,0,0,3,0,5,7,9,8,2,4] [] [] t54866 = true := by
  decide +kernel
def t54865 : CertTree := (.conflictDup 4 6 8 11)
theorem t54865_ok : checkTreeNode 12 85 10 [1,0,0,3,9,5,7,0,8,2,4] [] [] t54865 = true := by
  decide +kernel
def t54864 : CertTree := (.conflictDup 2 4 5 7)
theorem t54864_ok : checkTreeNode 12 85 10 [1,0,9,3,0,5,7,0,8,2,4] [] [] t54864 = true := by
  decide +kernel
def t54863 : CertTree := (.conflictDup 0 2 8 10)
theorem t54863_ok : checkTreeNode 12 85 10 [1,9,0,3,0,5,7,0,8,2,4] [] [] t54863 = true := by
  decide +kernel
def t54862 : CertTree := (.dual 48 [(2,p 0x5cb41c4a0c4472906962882),(1,p 0x5c941c420c3c62905922082),(2,p 0x5c841c420c3c62904922082),(3,p 0x22420e34529038e1882),(1,p 0x421014a50a1082)] [])
theorem t54862_ok : checkTreeNode 12 85 10 [1,0,0,3,0,5,7,0,8,2,4] [9] [] t54862 = true := by
  decide +kernel
def t54861 : CertTree := (.conflictDup 6 8 8 11)
theorem t54861_ok : checkTreeNode 12 85 10 [1,0,0,3,0,5,7,8,9,2,4] [] [] t54861 = true := by
  decide +kernel
def t54860 : CertTree := (.conflictDup 3 5 5 7)
theorem t54860_ok : checkTreeNode 12 85 10 [1,0,0,3,9,5,7,8,0,2,4] [] [] t54860 = true := by
  decide +kernel
def t54859 : CertTree := (.conflictDup 2 4 5 7)
theorem t54859_ok : checkTreeNode 12 85 10 [1,0,9,3,0,5,7,8,0,2,4] [] [] t54859 = true := by
  decide +kernel
def t54858 : CertTree := (.advance 0 2 t91204)
theorem t54858_ok : checkTreeNode 12 85 10 [1,9,0,3,0,5,7,8,0,2,4] [] [] t54858 = true := by
  dsimp only [t54858, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t91204_ok]
  decide +kernel
def t54857 : CertTree := (.dual 48 [(2,p 0xb96940b49c4a4c4472906962882),(1,p 0x5cb4a04a4e3c62905922082),(2,p 0x2e5a503c62904922082),(3,p 0x5a5234529038e1882),(1,p 0x14a50a1082)] [])
theorem t54857_ok : checkTreeNode 12 85 10 [1,0,0,3,0,5,7,8,0,2,4] [9] [] t54857 = true := by
  decide +kernel
def t54856 : CertTree := (.conflictDup 2 4 8 10)
theorem t54856_ok : checkTreeNode 12 85 10 [1,0,8,3,0,5,7,0,9,2,4] [] [] t54856 = true := by
  decide +kernel
def t54855 : CertTree := (.branch false t91200 [(1,t91201),(4,t91202),(8,t91203)])
theorem t54855_ok : checkTreeNode 12 85 10 [1,0,8,3,0,5,7,9,0,2,4] [] [] t54855 = true := by
  dsimp only [t54855, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t91200_ok,t91201_ok,t91202_ok,t91203_ok]
  decide +kernel
def t54854 : CertTree := (.conflictDup 3 5 5 7)
theorem t54854_ok : checkTreeNode 12 85 10 [1,0,8,3,9,5,7,0,0,2,4] [] [] t54854 = true := by
  decide +kernel
def t54853 : CertTree := (.dual 10000 [(3333,p 0x5d121071a2948),(3334,p 0x4210)] [])
theorem t54853_ok : checkTreeNode 12 85 10 [1,9,8,3,0,5,7,0,0,2,4] [] [] t54853 = true := by
  decide +kernel
def t54852 : CertTree := (.dual 48 [(2,p 0xbae5a0e250622394818a3162882),(1,p 0xbae4a0e21061e314814a3122082),(2,p 0x5d7210710830f18a4122082),(3,p 0x2e890838d14a40e1882),(1,p 0x421014a50a1082)] [])
theorem t54852_ok : checkTreeNode 12 85 10 [1,0,8,3,0,5,7,0,0,2,4] [9] [] t54852 = true := by
  decide +kernel
def t54851 : CertTree := (.branch false t91195 [(2,t91196),(4,t91197),(7,t91198),(8,t91199)])
theorem t54851_ok : checkTreeNode 12 85 10 [1,8,0,3,0,5,7,0,0,2,4] [] [] t54851 = true := by
  dsimp only [t54851, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t91195_ok,t91196_ok,t91197_ok,t91198_ok,t91199_ok]
  decide +kernel
def t54850 : CertTree := (.branch false t91190 [(2,t91191),(4,t91192),(6,t91193),(7,t91194)])
theorem t54850_ok : checkTreeNode 12 85 10 [1,7,0,3,0,5,0,0,9,2,4] [] [] t54850 = true := by
  dsimp only [t54850, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t91190_ok,t91191_ok,t91192_ok,t91193_ok,t91194_ok]
  decide +kernel
def t54849 : CertTree := (.branch false t91185 [(2,t91186),(4,t91187),(6,t91188),(8,t91189)])
theorem t54849_ok : checkTreeNode 12 85 10 [1,7,0,3,0,5,0,9,0,2,4] [] [] t54849 = true := by
  dsimp only [t54849, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t91185_ok,t91186_ok,t91187_ok,t91188_ok,t91189_ok]
  decide +kernel
def t54848 : CertTree := (.branch false t91180 [(2,t91181),(4,t91182),(7,t91183),(8,t91184)])
theorem t54848_ok : checkTreeNode 12 85 10 [1,7,0,3,0,5,9,0,0,2,4] [] [] t54848 = true := by
  dsimp only [t54848, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t91180_ok,t91181_ok,t91182_ok,t91183_ok,t91184_ok]
  decide +kernel
def t54847 : CertTree := (.branch false t91175 [(2,t91176),(6,t91177),(7,t91178),(8,t91179)])
theorem t54847_ok : checkTreeNode 12 85 10 [1,7,0,3,9,5,0,0,0,2,4] [] [] t54847 = true := by
  dsimp only [t54847, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t91175_ok,t91176_ok,t91177_ok,t91178_ok,t91179_ok]
  decide +kernel
def t54846 : CertTree := (.dual 3 [(1,p 0x174511ce61a2948)] [])
theorem t54846_ok : checkTreeNode 12 85 10 [1,7,9,3,0,5,0,0,0,2,4] [] [] t54846 = true := by
  decide +kernel
def t54845 : CertTree := (.dual 48 [(2,p 0x175d724e622394834518828c2),(1,p 0x175d320e61e31482c418820c2),(2,p 0x175d120e61e314824418820c2),(3,p 0x174511ce61a29481c318818c2),(1,p 0x44739c294a)] [])
theorem t54845_ok : checkTreeNode 12 85 10 [1,7,0,3,0,5,0,0,0,2,4] [9] [] t54845 = true := by
  decide +kernel
def t29278 : CertTree := (.dual 10000 [(161,p 0x2e51cc4482906922082),(1291,p 0x2241cc3c62904922082),(483,p 0x2239cc34629048a1082)] [])
theorem t29278_ok : checkTreeNode 12 85 9 [1,0,0,3,0,5,0,8,7,2,4] [] [] t29278 = true := by
  decide +kernel
def t29277 : CertTree := (.conflictDup 5 7 8 11)
theorem t29277_ok : checkTreeNode 12 85 9 [1,0,0,3,0,5,8,0,7,2,4] [] [] t29277 = true := by
  decide +kernel
def t29276 : CertTree := (.conflictDup 4 6 8 11)
theorem t29276_ok : checkTreeNode 12 85 9 [1,0,0,3,8,5,0,0,7,2,4] [] [] t29276 = true := by
  decide +kernel
def t29275 : CertTree := (.dual 10002 [(278,p 0x5d320e61e394818a3122082),(833,p 0x5d320e61e314814a3122082),(556,p 0x5511ce61a314814a3122082),(1389,p 0x39ce)] [])
theorem t29275_ok : checkTreeNode 12 85 9 [1,0,8,3,0,5,0,0,7,2,4] [] [] t29275 = true := by
  decide +kernel
def t29274 : CertTree := (.conflictDup 0 2 8 10)
theorem t29274_ok : checkTreeNode 12 85 9 [1,8,0,3,0,5,0,0,7,2,4] [] [] t29274 = true := by
  decide +kernel
def t29273 : CertTree := (.dual 48 [(2,p 0xbae49cc4472906962882),(1,p 0xba641cc3c62905922082),(2,p 0xba241cc3c62904922082),(3,p 0x8a239cc34529038e1882),(1,p 0x2239ce14a50a1082)] [])
theorem t29273_ok : checkTreeNode 12 85 9 [1,0,0,3,0,5,0,0,7,2,4] [8] [] t29273 = true := by
  decide +kernel
def t29272 : CertTree := (.dual 10000 [(161,p 0x2e51cc4482906922082),(1291,p 0x2241cc3c62904922082),(483,p 0x2239cc34629048a1082)] [])
theorem t29272_ok : checkTreeNode 12 85 9 [1,0,0,3,0,5,0,7,8,2,4] [] [] t29272 = true := by
  decide +kernel
def t29271 : CertTree := (.branch false t54878 [(1,t54879),(2,t54880),(4,t54881),(8,t54882)])
theorem t29271_ok : checkTreeNode 12 85 9 [1,0,0,3,0,5,8,7,0,2,4] [] [] t29271 = true := by
  dsimp only [t29271, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t54878_ok,t54879_ok,t54880_ok,t54881_ok,t54882_ok]
  decide +kernel
def t29270 : CertTree := (.branch false t54873 [(1,t54874),(2,t54875),(6,t54876),(8,t54877)])
theorem t29270_ok : checkTreeNode 12 85 9 [1,0,0,3,8,5,0,7,0,2,4] [] [] t29270 = true := by
  dsimp only [t29270, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t54873_ok,t54874_ok,t54875_ok,t54876_ok,t54877_ok]
  decide +kernel
def t29269 : CertTree := (.branch false t54868 [(1,t54869),(4,t54870),(6,t54871),(8,t54872)])
theorem t29269_ok : checkTreeNode 12 85 9 [1,0,8,3,0,5,0,7,0,2,4] [] [] t29269 = true := by
  dsimp only [t29269, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t54868_ok,t54869_ok,t54870_ok,t54871_ok,t54872_ok]
  decide +kernel
def t29268 : CertTree := (.advance 0 2 t54867)
theorem t29268_ok : checkTreeNode 12 85 9 [1,8,0,3,0,5,0,7,0,2,4] [] [] t29268 = true := by
  dsimp only [t29268, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t54867_ok]
  decide +kernel
def t29267 : CertTree := (.dual 48 [(2,p 0x172d282e49cc4472906962882),(1,p 0x172d282641cc3c62905922082),(2,p 0x172d282241cc3c62904922082),(3,p 0x2d292239cc34529038e1882),(1,p 0x39ce14a50a1082)] [])
theorem t29267_ok : checkTreeNode 12 85 9 [1,0,0,3,0,5,0,7,0,2,4] [8] [] t29267 = true := by
  decide +kernel
def t29266 : CertTree := (.branch false t54862 [(1,t54863),(2,t54864),(4,t54865),(7,t54866)])
theorem t29266_ok : checkTreeNode 12 85 9 [1,0,0,3,0,5,7,0,8,2,4] [] [] t29266 = true := by
  dsimp only [t29266, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t54862_ok,t54863_ok,t54864_ok,t54865_ok,t54866_ok]
  decide +kernel
def t29265 : CertTree := (.branch false t54857 [(1,t54858),(2,t54859),(4,t54860),(8,t54861)])
theorem t29265_ok : checkTreeNode 12 85 9 [1,0,0,3,0,5,7,8,0,2,4] [] [] t29265 = true := by
  dsimp only [t29265, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t54857_ok,t54858_ok,t54859_ok,t54860_ok,t54861_ok]
  decide +kernel
def t29264 : CertTree := (.dual 9999 [(588,p 0xbae5a0e290610828841079e3882),(1177,p 0x1744841c38a1082),(294,p 0xa1082)] [])
theorem t29264_ok : checkTreeNode 12 85 9 [1,0,0,3,8,5,7,0,0,2,4] [] [] t29264 = true := by
  decide +kernel
def t29263 : CertTree := (.branch false t54852 [(1,t54853),(4,t54854),(7,t54855),(8,t54856)])
theorem t29263_ok : checkTreeNode 12 85 9 [1,0,8,3,0,5,7,0,0,2,4] [] [] t29263 = true := by
  dsimp only [t29263, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t54852_ok,t54853_ok,t54854_ok,t54855_ok,t54856_ok]
  decide +kernel
def t29262 : CertTree := (.advance 0 2 t54851)
theorem t29262_ok : checkTreeNode 12 85 9 [1,8,0,3,0,5,7,0,0,2,4] [] [] t29262 = true := by
  dsimp only [t29262, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t54851_ok]
  decide +kernel
def t29261 : CertTree := (.dual 48 [(2,p 0x175cb41c4a0c4472906962882),(1,p 0x175c941c420c3c62905922082),(2,p 0x175c841c420c3c62904922082),(3,p 0xba2420e34529038e1882),(1,p 0x421014a50a1082)] [])
theorem t29261_ok : checkTreeNode 12 85 9 [1,0,0,3,0,5,7,0,0,2,4] [8] [] t29261 = true := by
  decide +kernel
def t29260 : CertTree := (.branch false t54845 [(2,t54846),(4,t54847),(6,t54848),(7,t54849),(8,t54850)])
theorem t29260_ok : checkTreeNode 12 85 9 [1,7,0,3,0,5,0,0,0,2,4] [] [] t29260 = true := by
  dsimp only [t29260, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t54845_ok,t54846_ok,t54847_ok,t54848_ok,t54849_ok,t54850_ok]
  decide +kernel
def t14878 : CertTree := (.branch false t29273 [(1,t29274),(2,t29275),(4,t29276),(6,t29277),(7,t29278)])
theorem t14878_ok : checkTreeNode 12 85 8 [1,0,0,3,0,5,0,0,7,2,4] [] [] t14878 = true := by
  dsimp only [t14878, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t29273_ok,t29274_ok,t29275_ok,t29276_ok,t29277_ok,t29278_ok]
  decide +kernel
def t14877 : CertTree := (.branch false t29267 [(1,t29268),(2,t29269),(4,t29270),(6,t29271),(8,t29272)])
theorem t14877_ok : checkTreeNode 12 85 8 [1,0,0,3,0,5,0,7,0,2,4] [] [] t14877 = true := by
  dsimp only [t14877, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t29267_ok,t29268_ok,t29269_ok,t29270_ok,t29271_ok,t29272_ok]
  decide +kernel
def t14876 : CertTree := (.branch false t29261 [(1,t29262),(2,t29263),(4,t29264),(7,t29265),(8,t29266)])
theorem t14876_ok : checkTreeNode 12 85 8 [1,0,0,3,0,5,7,0,0,2,4] [] [] t14876 = true := by
  dsimp only [t14876, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t29261_ok,t29262_ok,t29263_ok,t29264_ok,t29265_ok,t29266_ok]
  decide +kernel
def t14875 : CertTree := (.dual 10003 [(488,p 0x175d728e610728839069a3082),(366,p 0x175d120e60e72873906922082),(1219,p 0x1544739c38a1082),(244,p 0x111ce70a1082)] [])
theorem t14875_ok : checkTreeNode 12 85 8 [1,0,0,3,7,5,0,0,0,2,4] [] [] t14875 = true := by
  decide +kernel
def t14874 : CertTree := (.dual 10003 [(556,p 0x175d520e61e394818a3122082),(1111,p 0x1755120e61a314814a3122082)] [])
theorem t14874_ok : checkTreeNode 12 85 8 [1,0,7,3,0,5,0,0,0,2,4] [] [] t14874 = true := by
  decide +kernel
def t14873 : CertTree := (.advance 0 2 t29260)
theorem t14873_ok : checkTreeNode 12 85 8 [1,7,0,3,0,5,0,0,0,2,4] [] [] t14873 = true := by
  dsimp only [t14873, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t29260_ok]
  decide +kernel
def t14872 : CertTree := (.dual 48 [(2,p 0x2ebae49cc4472906962882),(1,p 0x2eba641cc3c62905922082),(2,p 0x2eba241cc3c62904922082),(3,p 0x2e8a239cc34529038e1882),(1,p 0x2239ce14a50a1082)] [])
theorem t14872_ok : checkTreeNode 12 85 8 [1,0,0,3,0,5,0,0,0,2,4] [7] [] t14872 = true := by
  decide +kernel
def t6967 : CertTree := (.branch false t14872 [(1,t14873),(2,t14874),(4,t14875),(6,t14876),(7,t14877),(8,t14878)])
theorem t6967_ok : checkTreeNode 12 85 7 [1,0,0,3,0,5,0,0,0,2,4] [] [] t6967 = true := by
  dsimp only [t6967, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t14872_ok,t14873_ok,t14874_ok,t14875_ok,t14876_ok,t14877_ok,t14878_ok]
  decide +kernel
def t2649 : CertTree := (.advance 9 11 t6967)
theorem t2649_ok : checkTreeNode 12 85 6 [1,0,0,3,0,5,0,0,0,2,4] [] [] t2649 = true := by
  dsimp only [t2649, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t6967_ok]
  decide +kernel
end Pure12L85
