import Pure12L85C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000

namespace Pure12L85
open LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge
open LeapsInBounds.Golomb
def t190658 : CertTree := (.conflictDup 3 6 7 9)
theorem t190658_ok : checkTreeNode 12 85 14 [1,4,0,6,12,3,11,13,8,2,7] [] [] t190658 = true := by
  decide +kernel
def t190657 : CertTree := (.conflictDup 1 3 8 11)
theorem t190657_ok : checkTreeNode 12 85 14 [1,4,13,6,12,3,11,0,8,2,7] [] [] t190657 = true := by
  decide +kernel
def t190656 : CertTree := (.dual 48 [(2,p 0xb968389418420a34518828c2),(1,p 0x5c941c420c2c418820c2),(2,p 0x5c841c420c24418820c2),(3,p 0x22420e1c318818c2),(1,p 0x4210)] [])
theorem t190656_ok : checkTreeNode 12 85 14 [1,4,0,6,12,3,11,0,8,2,7] [13] [] t190656 = true := by
  decide +kernel
def t165470 : CertTree := (.conflictDup 1 3 8 10)
theorem t165470_ok : checkTreeNode 12 85 13 [1,4,10,0,8,3,0,6,12,2,7] [] [] t165470 = true := by
  decide +kernel
def t165469 : CertTree := (.conflictDup 0 3 5 7)
theorem t165469_ok : checkTreeNode 12 85 13 [1,4,10,0,8,3,12,6,0,2,7] [] [] t165469 = true := by
  decide +kernel
def t165468 : CertTree := (.dual 5 [(1,p 0x2e525044839839ca)] [])
theorem t165468_ok : checkTreeNode 12 85 13 [1,4,10,12,8,3,0,6,0,2,7] [] [] t165468 = true := by
  decide +kernel
def t165467 : CertTree := (.dual 48 [(2,p 0x5cb4a0b92730839478c41852082902),(1,p 0x5cb4a0990730739468a41842082102),(2,p 0x5cb4a0890730739468841842082102),(3,p 0x5a524473982908),(1,p 0x739c2108)] [])
theorem t165467_ok : checkTreeNode 12 85 13 [1,4,10,0,8,3,0,6,0,2,7] [12] [] t165467 = true := by
  decide +kernel
def t165466 : CertTree := (.dual 6 [(1,p 0x1e314824418820c2)] [])
theorem t165466_ok : checkTreeNode 12 85 13 [1,4,0,6,0,3,11,12,8,2,7] [] [] t165466 = true := by
  decide +kernel
def t165465 : CertTree := (.branch false t190656 [(2,t190657),(7,t190658)])
theorem t165465_ok : checkTreeNode 12 85 13 [1,4,0,6,12,3,11,0,8,2,7] [] [] t165465 = true := by
  dsimp only [t165465, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t190656_ok,t190657_ok,t190658_ok]
  decide +kernel
def t165464 : CertTree := (.conflictDup 0 3 8 11)
theorem t165464_ok : checkTreeNode 12 85 13 [1,4,12,6,0,3,11,0,8,2,7] [] [] t165464 = true := by
  decide +kernel
def t165463 : CertTree := (.dual 48 [(2,p 0x2e5a0e250622394834518828c2),(1,p 0x2e4a0e21061e31482c418820c2),(2,p 0x2e420e21061e314824418820c2),(3,p 0x1121071a29481c318818c2),(1,p 0x8420294a)] [])
theorem t165463_ok : checkTreeNode 12 85 13 [1,4,0,6,0,3,11,0,8,2,7] [12] [] t165463 = true := by
  decide +kernel
def t129259 : CertTree := (.dual 48 [(2,p 0x990628f34518828c2),(1,p 0x88e628d2c418820c2),(2,p 0x88e628d24418820c2),(3,p 0x78c628b1c318818c2),(1,p 0x63182108)] [])
theorem t129259_ok : checkTreeNode 12 85 12 [1,4,0,0,6,0,3,11,8,2,7] [] [] t129259 = true := by
  decide +kernel
def t129258 : CertTree := (.conflictDup 4 6 8 11)
theorem t129258_ok : checkTreeNode 12 85 12 [1,4,0,0,6,11,3,0,8,2,7] [] [] t129258 = true := by
  decide +kernel
def t129257 : CertTree := (.conflictDup 3 5 8 11)
theorem t129257_ok : checkTreeNode 12 85 12 [1,4,0,11,6,0,3,0,8,2,7] [] [] t129257 = true := by
  decide +kernel
def t129256 : CertTree := (.dual 10003 [(667,p 0x2e5a0e44731468a41852082902),(2000,p 0x22420e3c63142908)] [])
theorem t129256_ok : checkTreeNode 12 85 12 [1,4,11,0,6,0,3,0,8,2,7] [] [] t129256 = true := by
  decide +kernel
def t129255 : CertTree := (.dual 48 [(2,p 0x5cb41c990628f34518828c2),(1,p 0x5c941c88e628d2c418820c2),(2,p 0x5c841c88e628d24418820c2),(3,p 0x44841c78c628b1c318818c2),(1,p 0x1084063182108)] [])
theorem t129255_ok : checkTreeNode 12 85 12 [1,4,0,0,6,0,3,0,8,2,7] [11] [] t129255 = true := by
  decide +kernel
def t128973 : CertTree := (.branch false t165467 [(3,t165468),(6,t165469),(8,t165470)])
theorem t128973_ok : checkTreeNode 12 85 12 [1,4,10,0,8,3,0,6,0,2,7] [] [] t128973 = true := by
  dsimp only [t128973, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t165467_ok,t165468_ok,t165469_ok,t165470_ok]
  decide +kernel
def t128972 : CertTree := (.dual 10002 [(1667,p 0x1120e61e314824418820c2),(1666,p 0x739c294a)] [])
theorem t128972_ok : checkTreeNode 12 85 12 [1,4,0,6,0,3,0,11,8,2,7] [] [] t128972 = true := by
  decide +kernel
def t128971 : CertTree := (.branch false t165463 [(2,t165464),(4,t165465),(7,t165466)])
theorem t128971_ok : checkTreeNode 12 85 12 [1,4,0,6,0,3,11,0,8,2,7] [] [] t128971 = true := by
  dsimp only [t128971, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t165463_ok,t165464_ok,t165465_ok,t165466_ok]
  decide +kernel
def t128970 : CertTree := (.conflictDup 3 5 8 11)
theorem t128970_ok : checkTreeNode 12 85 12 [1,4,0,6,11,3,0,0,8,2,7] [] [] t128970 = true := by
  decide +kernel
def t128969 : CertTree := (.conflictDup 2 4 8 11)
theorem t128969_ok : checkTreeNode 12 85 12 [1,4,11,6,0,3,0,0,8,2,7] [] [] t128969 = true := by
  decide +kernel
def t128968 : CertTree := (.dual 48 [(2,p 0x5d724e622394834518828c2),(1,p 0x5d320e61e31482c418820c2),(2,p 0x5d120e61e314824418820c2),(3,p 0x4511ce61a29481c318818c2),(1,p 0x44739c294a)] [])
theorem t128968_ok : checkTreeNode 12 85 12 [1,4,0,6,0,3,0,0,8,2,7] [11] [] t128968 = true := by
  decide +kernel
def t91735 : CertTree := (.branch false t129255 [(2,t129256),(3,t129257),(5,t129258),(7,t129259)])
theorem t91735_ok : checkTreeNode 12 85 11 [1,4,0,0,6,0,3,0,8,2,7] [] [] t91735 = true := by
  dsimp only [t91735, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t129255_ok,t129256_ok,t129257_ok,t129258_ok,t129259_ok]
  decide +kernel
def t91532 : CertTree := (.dual 5 [(1,p 0x1120e60e728d24418818c2)] [])
theorem t91532_ok : checkTreeNode 12 85 11 [1,4,0,0,8,3,0,6,10,2,7] [] [] t91532 = true := by
  decide +kernel
def t91531 : CertTree := (.dual 10002 [(682,p 0x5cb4a05a4e292614929134618830c2),(227,p 0xb94940b1c318818c2),(1136,p 0x18c6)] [])
theorem t91531_ok : checkTreeNode 12 85 11 [1,4,0,0,8,3,10,6,0,2,7] [] [] t91531 = true := by
  decide +kernel
def t91530 : CertTree := (.dual 10002 [(208,p 0x5cb4a0b96730a39441c834618830c2),(209,p 0x5cb4a0a94730839441c834618830c2),(833,p 0x2e5a5044839839ca24418820c2)] [])
theorem t91530_ok : checkTreeNode 12 85 11 [1,4,0,10,8,3,0,6,0,2,7] [] [] t91530 = true := by
  decide +kernel
def t91529 : CertTree := (.advance 4 6 t128973)
theorem t91529_ok : checkTreeNode 12 85 11 [1,4,10,0,8,3,0,6,0,2,7] [] [] t91529 = true := by
  dsimp only [t91529, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t128973_ok]
  decide +kernel
def t91528 : CertTree := (.dual 48 [(2,p 0xb96941724e610728f34518828c2),(1,p 0xb96941320e60e728d2c418820c2),(2,p 0xb96941120e60e728d24418820c2),(3,p 0xb4a488e730b1c318818c2),(1,p 0x739c2108)] [])
theorem t91528_ok : checkTreeNode 12 85 11 [1,4,0,0,8,3,0,6,0,2,7] [10] [] t91528 = true := by
  decide +kernel
def t91527 : CertTree := (.branch false t128968 [(2,t128969),(4,t128970),(6,t128971),(7,t128972)])
theorem t91527_ok : checkTreeNode 12 85 11 [1,4,0,6,0,3,0,0,8,2,7] [] [] t91527 = true := by
  dsimp only [t91527, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t128968_ok,t128969_ok,t128970_ok,t128971_ok,t128972_ok]
  decide +kernel
def t91526 : CertTree := (.dual 10002 [(1667,p 0x2a420e21061e314824418820c2),(1666,p 0x8420294a)] [])
theorem t91526_ok : checkTreeNode 12 85 11 [1,4,0,6,0,3,8,0,10,2,7] [] [] t91526 = true := by
  decide +kernel
def t91525 : CertTree := (.dual 10000 [(270,p 0x5cb4a05a4e2d2622414834618830c2),(271,p 0x5cb4a0524e29262239482c418820c2),(810,p 0x1729281e314824418820c2)] [])
theorem t91525_ok : checkTreeNode 12 85 11 [1,4,0,6,0,3,8,10,0,2,7] [] [] t91525 = true := by
  decide +kernel
def t91524 : CertTree := (.dual 10002 [(513,p 0x5d72d0716830a41442083c718838c2),(769,p 0xba2420e1c318818c2),(256,p 0x2a4210)] [])
theorem t91524_ok : checkTreeNode 12 85 11 [1,4,0,6,10,3,8,0,0,2,7] [] [] t91524 = true := by
  decide +kernel
def t91523 : CertTree := (.dual 8 [(1,p 0xbaa420e21061a3148),(1,p 0xba2420e21061a3148)] [])
theorem t91523_ok : checkTreeNode 12 85 11 [1,4,10,6,0,3,8,0,0,2,7] [] [] t91523 = true := by
  decide +kernel
def t91522 : CertTree := (.dual 48 [(2,p 0xbae5a0e250622394834518828c2),(1,p 0xbae4a0e21061e31482c418820c2),(2,p 0xbae420e21061e314824418820c2),(3,p 0x5d121071a29481c318818c2),(1,p 0x8420294a)] [])
theorem t91522_ok : checkTreeNode 12 85 11 [1,4,0,6,0,3,8,0,0,2,7] [10] [] t91522 = true := by
  decide +kernel
def t55319 : CertTree := (.advance 8 10 t91735)
theorem t55319_ok : checkTreeNode 12 85 10 [1,4,0,0,6,0,3,0,8,2,7] [] [] t55319 = true := by
  dsimp only [t55319, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t91735_ok]
  decide +kernel
def t55121 : CertTree := (.branch false t91528 [(2,t91529),(3,t91530),(6,t91531),(8,t91532)])
theorem t55121_ok : checkTreeNode 12 85 10 [1,4,0,0,8,3,0,6,0,2,7] [] [] t55121 = true := by
  dsimp only [t55121, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t91528_ok,t91529_ok,t91530_ok,t91531_ok,t91532_ok]
  decide +kernel
def t55120 : CertTree := (.advance 8 10 t91527)
theorem t55120_ok : checkTreeNode 12 85 10 [1,4,0,6,0,3,0,0,8,2,7] [] [] t55120 = true := by
  dsimp only [t55120, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t91527_ok]
  decide +kernel
def t55119 : CertTree := (.branch false t91522 [(2,t91523),(4,t91524),(7,t91525),(8,t91526)])
theorem t55119_ok : checkTreeNode 12 85 10 [1,4,0,6,0,3,8,0,0,2,7] [] [] t55119 = true := by
  dsimp only [t55119, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t91522_ok,t91523_ok,t91524_ok,t91525_ok,t91526_ok]
  decide +kernel
def t29576 : CertTree := (.advance 9 11 t55319)
theorem t29576_ok : checkTreeNode 12 85 9 [1,4,0,0,6,0,3,0,8,2,7] [] [] t29576 = true := by
  dsimp only [t29576, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t55319_ok]
  decide +kernel
def t29575 : CertTree := (.dual 10000 [(833,p 0xb96940b49c890628f2c518828c2),(278,p 0x5ca4a078e628b1c318818c2),(556,p 0xa4a478e628b1c318818c2)] [])
theorem t29575_ok : checkTreeNode 12 85 9 [1,4,0,0,6,0,3,8,0,2,7] [] [] t29575 = true := by
  decide +kernel
def t29574 : CertTree := (.dual 9998 [(444,p 0xbae5a0e2d061482913c718838c2),(223,p 0x5d5210710830d1c318818c2),(889,p 0x2e890838b1c318818c2)] [])
theorem t29574_ok : checkTreeNode 12 85 9 [1,4,0,0,6,8,3,0,0,2,7] [] [] t29574 = true := by
  decide +kernel
def t29573 : CertTree := (.dual 10000 [(1111,p 0xbae520e44831439882c518828c2),(556,p 0xa4a4398c)] [])
theorem t29573_ok : checkTreeNode 12 85 9 [1,4,0,8,6,0,3,0,0,2,7] [] [] t29573 = true := by
  decide +kernel
def t29572 : CertTree := (.dual 10001 [(370,p 0xbae5a0e44831478a41852082902),(371,p 0xbae520e44831468a41852082902),(740,p 0xba2420e3c63142908),(741,p 0xaa2420e3c63142908)] [])
theorem t29572_ok : checkTreeNode 12 85 9 [1,4,8,0,6,0,3,0,0,2,7] [] [] t29572 = true := by
  decide +kernel
def t29571 : CertTree := (.dual 48 [(2,p 0x175cb41c990628f34518828c2),(1,p 0x175c941c88e628d2c418820c2),(2,p 0x175c841c88e628d24418820c2),(3,p 0x1744841c78c628b1c318818c2),(1,p 0x1084063182108)] [])
theorem t29571_ok : checkTreeNode 12 85 9 [1,4,0,0,6,0,3,0,0,2,7] [8] [] t29571 = true := by
  decide +kernel
def t29451 : CertTree := (.dual 3 [(1,p 0x2239cc34b1c318818c2)] [])
theorem t29451_ok : checkTreeNode 12 85 9 [1,4,0,0,0,3,0,6,8,2,7] [] [] t29451 = true := by
  decide +kernel
def t29450 : CertTree := (.dual 9999 [(357,p 0xb96940b49c5a4c45134618830c2),(357,p 0xb96940a49c524c44f2c418820c2),(1072,p 0x52523491c318818c2)] [])
theorem t29450_ok : checkTreeNode 12 85 9 [1,4,0,0,0,3,8,6,0,2,7] [] [] t29450 = true := by
  decide +kernel
def t29449 : CertTree := (.advance 9 11 t55121)
theorem t29449_ok : checkTreeNode 12 85 9 [1,4,0,0,8,3,0,6,0,2,7] [] [] t29449 = true := by
  dsimp only [t29449, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t55121_ok]
  decide +kernel
def t29448 : CertTree := (.dual 9996 [(185,p 0xb9694172ce626414834618830c2),(185,p 0xb96941728e622414834618830c2),(926,p 0xb96941120e61e314824418820c2)] [])
theorem t29448_ok : checkTreeNode 12 85 9 [1,4,0,8,0,3,0,6,0,2,7] [] [] t29448 = true := by
  decide +kernel
def t29447 : CertTree := (.dual 10002 [(1429,p 0xb96941120e61e68841842082102),(1428,p 0x12948f1ce61a2108)] [])
theorem t29447_ok : checkTreeNode 12 85 9 [1,4,8,0,0,3,0,6,0,2,7] [] [] t29447 = true := by
  decide +kernel
def t29446 : CertTree := (.dual 48 [(2,p 0x172d282e49cc44f34518828c2),(1,p 0x172d282641cc3cd2c418820c2),(2,p 0x172d282241cc3cd24418820c2),(3,p 0x2d292239cc34b1c318818c2),(1,p 0x1ce7162108)] [])
theorem t29446_ok : checkTreeNode 12 85 9 [1,4,0,0,0,3,0,6,0,2,7] [8] [] t29446 = true := by
  decide +kernel
def t29445 : CertTree := (.advance 9 11 t55120)
theorem t29445_ok : checkTreeNode 12 85 9 [1,4,0,6,0,3,0,0,8,2,7] [] [] t29445 = true := by
  dsimp only [t29445, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t55120_ok]
  decide +kernel
def t29444 : CertTree := (.dual 10003 [(417,p 0xb9694172ce622414834618830c2),(833,p 0xb96941120e61e314824418820c2)] [])
theorem t29444_ok : checkTreeNode 12 85 9 [1,4,0,6,0,3,0,8,0,2,7] [] [] t29444 = true := by
  decide +kernel
def t29443 : CertTree := (.advance 9 11 t55119)
theorem t29443_ok : checkTreeNode 12 85 9 [1,4,0,6,0,3,8,0,0,2,7] [] [] t29443 = true := by
  dsimp only [t29443, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t55119_ok]
  decide +kernel
def t29442 : CertTree := (.dual 9998 [(417,p 0xbaea94730839441c834618830c2),(416,p 0xbaea90730839439c834618830c2),(1250,p 0xaa239ce)] [])
theorem t29442_ok : checkTreeNode 12 85 9 [1,4,0,6,8,3,0,0,0,2,7] [] [] t29442 = true := by
  decide +kernel
def t29441 : CertTree := (.dual 48 [(2,p 0xbaeb9273111ca40c51852882942),(1,p 0x2eba641cc3c62902946),(2,p 0x175d120e61e3148),(3,p 0x174511ce61a2948),(1,p 0x44739c294a)] [])
theorem t29441_ok : checkTreeNode 12 85 9 [1,4,8,6,0,3,0,0,0,2,7] [] [] t29441 = true := by
  decide +kernel
def t29440 : CertTree := (.dual 48 [(2,p 0x175d724e622394834518828c2),(1,p 0x175d320e61e31482c418820c2),(2,p 0x175d120e61e314824418820c2),(3,p 0x174511ce61a29481c318818c2),(1,p 0x44739c294a)] [])
theorem t29440_ok : checkTreeNode 12 85 9 [1,4,0,6,0,3,0,0,0,2,7] [8] [] t29440 = true := by
  decide +kernel
def t15063 : CertTree := (.conflictDup 5 7 9 11)
theorem t15063_ok : checkTreeNode 12 85 8 [1,4,0,0,0,6,3,0,0,2,7] [] [] t15063 = true := by
  decide +kernel
def t15062 : CertTree := (.conflictDup 5 7 8 10)
theorem t15062_ok : checkTreeNode 12 85 8 [1,4,0,0,0,6,3,0,7,2,0] [] [] t15062 = true := by
  decide +kernel
def t15061 : CertTree := (.dual 10001 [(180,p 0x5cb5a8b96940b49c524c45134618830c2),(541,p 0x5cb5a8b96940a49c4a4c44f2c418820c2),(450,p 0x172d6a2e52503cd24418820c2),(451,p 0x5cb5a852523491c318818c2)] [])
theorem t15061_ok : checkTreeNode 12 85 8 [1,4,0,0,0,6,3,7,0,2,0] [] [] t15061 = true := by
  decide +kernel
def t15060 : CertTree := (.dual 9998 [(133,p 0x5cb5a8bae5a0e2d061482913c718838c2),(267,p 0x5cb5a8bae5a0e2d0614829134618830c2),(133,p 0x5cb5a8bae520e250610829134618830c2),(1067,p 0x172d6a2e890838b1c318818c2)] [])
theorem t15060_ok : checkTreeNode 12 85 8 [1,4,0,0,7,6,3,0,0,2,0] [] [] t15060 = true := by
  decide +kernel
def t15059 : CertTree := (.dual 10003 [(556,p 0x5cb5a8bae520e21061e394824418820c2),(1111,p 0x5cb5a8baa420e21061e394824418820c2)] [])
theorem t15059_ok : checkTreeNode 12 85 8 [1,4,0,7,0,6,3,0,0,2,0] [] [] t15059 = true := by
  decide +kernel
def t15058 : CertTree := (.dual 10002 [(182,p 0x5cb5a8bae5a0e29062278e41872083902),(727,p 0x2e5ad45d121071e58841842082102),(2909,p 0x2e5ad45512107162108),(546,p 0x2e5ad42108162108)] [])
theorem t15058_ok : checkTreeNode 12 85 8 [1,4,7,0,0,6,3,0,0,2,0] [] [] t15058 = true := by
  decide +kernel
def t15057 : CertTree := (.dual 48 [(2,p 0xb96b5175cb41c4a0c44f34518828c2),(1,p 0xb96b5175c941c420c3cd2c418820c2),(2,p 0xb96b5175c841c420c3cd24418820c2),(3,p 0x5cb5a8ba2420e34b1c318818c2),(1,p 0x2e5ad42108162108),(15,p 0x5ad6)] [])
theorem t15057_ok : checkTreeNode 12 85 8 [1,4,0,0,0,6,3,0,0,2,0] [7] [] t15057 = true := by
  decide +kernel
def t15056 : CertTree := (.branch false t29571 [(2,t29572),(3,t29573),(5,t29574),(7,t29575),(8,t29576)])
theorem t15056_ok : checkTreeNode 12 85 8 [1,4,0,0,6,0,3,0,0,2,7] [] [] t15056 = true := by
  dsimp only [t15056, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t29571_ok,t29572_ok,t29573_ok,t29574_ok,t29575_ok,t29576_ok]
  decide +kernel
def t15055 : CertTree := (.dual 10003 [(725,p 0x5cb5a85ad25ca41c88e628f2c518828c2),(1014,p 0x5cb5a85ad254841c78e628b1c318818c2),(145,p 0x172d6a16b48842078c628b1c318818c2),(435,p 0xb96b5063182108)] [])
theorem t15055_ok : checkTreeNode 12 85 8 [1,4,0,0,6,0,3,0,7,2,0] [] [] t15055 = true := by
  decide +kernel
def t15054 : CertTree := (.dual 10000 [(833,p 0x5cb5a8b96940a49c890628d2c518828c2),(417,p 0x5cb5a8b96940a49c890628d24418820c2),(1250,p 0xb5ac318c),(3750,p 0x5ad6)] [])
theorem t15054_ok : checkTreeNode 12 85 8 [1,4,0,0,6,0,3,7,0,2,0] [] [] t15054 = true := by
  decide +kernel
def t15053 : CertTree := (.dual 9998 [(133,p 0x5cb5a8bae5a0e2d061482913c718838c2),(267,p 0x5cb5a8bae5a0e2d0614829134618830c2),(133,p 0x5cb5a8bae520e250610829134618830c2),(1067,p 0x172d6a2e890838b1c318818c2)] [])
theorem t15053_ok : checkTreeNode 12 85 8 [1,4,0,0,6,7,3,0,0,2,0] [] [] t15053 = true := by
  decide +kernel
def t15052 : CertTree := (.dual 8 [(1,p 0x5cb5a8bae520e44731439882c518820c2),(1,p 0xb5ac318c),(3,p 0x5ad6)] [])
theorem t15052_ok : checkTreeNode 12 85 8 [1,4,0,7,6,0,3,0,0,2,0] [] [] t15052 = true := by
  decide +kernel
def t15051 : CertTree := (.dual 13 [(1,p 0x5cb5a8bae5a0e4c831478c41852082902),(1,p 0x5cb5a8ba2420e3c63142908)] [])
theorem t15051_ok : checkTreeNode 12 85 8 [1,4,7,0,6,0,3,0,0,2,0] [] [] t15051 = true := by
  decide +kernel
def t15050 : CertTree := (.dual 48 [(2,p 0xb96b5175cb41c990628f34518828c2),(1,p 0xb96b5175c941c88e628d2c418820c2),(2,p 0xb96b5175c841c88e628d24418820c2),(3,p 0xb96b51744841c78c628b1c318818c2),(1,p 0x172d6a1084063182108),(15,p 0x5ad6)] [])
theorem t15050_ok : checkTreeNode 12 85 8 [1,4,0,0,6,0,3,0,0,2,0] [7] [] t15050 = true := by
  decide +kernel
def t14994 : CertTree := (.branch false t29446 [(2,t29447),(3,t29448),(4,t29449),(6,t29450),(8,t29451)])
theorem t14994_ok : checkTreeNode 12 85 8 [1,4,0,0,0,3,0,6,0,2,7] [] [] t14994 = true := by
  dsimp only [t14994, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t29446_ok,t29447_ok,t29448_ok,t29449_ok,t29450_ok,t29451_ok]
  decide +kernel
def t14993 : CertTree := (.dual 48 [(2,p 0x5cb5a85ad22d682e49cc44f34518828c2),(1,p 0x5cb5a85ad22d682641cc3cd2c418820c2),(2,p 0x5cb5a85ad22d682241cc3cd24418820c2),(3,p 0x2e5ad42d692239cc34b1c318818c2),(1,p 0x2e5ad41ce7162108),(15,p 0x5ad6)] [])
theorem t14993_ok : checkTreeNode 12 85 8 [1,4,0,0,0,3,0,6,7,2,0] [] [] t14993 = true := by
  decide +kernel
def t14992 : CertTree := (.dual 10001 [(180,p 0x5cb5a8b96940b49c524c45134618830c2),(541,p 0x5cb5a8b96940a49c4a4c44f2c418820c2),(450,p 0x172d6a2e52503cd24418820c2),(451,p 0x5cb5a852523491c318818c2)] [])
theorem t14992_ok : checkTreeNode 12 85 8 [1,4,0,0,0,3,7,6,0,2,0] [] [] t14992 = true := by
  decide +kernel
def t14991 : CertTree := (.dual 5 [(1,p 0x5cb5a8b94941120e60e728d24418818c2),(2,p 0x5ad6)] [])
theorem t14991_ok : checkTreeNode 12 85 8 [1,4,0,0,7,3,0,6,0,2,0] [] [] t14991 = true := by
  decide +kernel
def t14990 : CertTree := (.dual 5 [(1,p 0x5cb5a8b94941120e61e314824418818c2),(2,p 0x5ad6)] [])
theorem t14990_ok : checkTreeNode 12 85 8 [1,4,0,7,0,3,0,6,0,2,0] [] [] t14990 = true := by
  decide +kernel
def t14989 : CertTree := (.dual 20 [(3,p 0x5cb5a8b96941120e61e68841842082102),(1,p 0x172d6a1494911ce61a2108),(1,p 0x2e5ad41ce7162108),(1,p 0xb96b50739c294a)] [])
theorem t14989_ok : checkTreeNode 12 85 8 [1,4,7,0,0,3,0,6,0,2,0] [] [] t14989 = true := by
  decide +kernel
def t14988 : CertTree := (.dual 48 [(2,p 0xb96b5172d282e49cc44f34518828c2),(1,p 0xb96b5172d282641cc3cd2c418820c2),(2,p 0xb96b5172d282241cc3cd24418820c2),(3,p 0x2e5ad42d292239cc34b1c318818c2),(1,p 0x2e5ad41ce7162108),(15,p 0x5ad6)] [])
theorem t14988_ok : checkTreeNode 12 85 8 [1,4,0,0,0,3,0,6,0,2,0] [7] [] t14988 = true := by
  decide +kernel
def t14987 : CertTree := (.conflictDup 5 7 9 11)
theorem t14987_ok : checkTreeNode 12 85 8 [1,4,0,0,0,3,6,0,0,2,7] [] [] t14987 = true := by
  decide +kernel
def t14986 : CertTree := (.conflictDup 5 7 8 10)
theorem t14986_ok : checkTreeNode 12 85 8 [1,4,0,0,0,3,6,0,7,2,0] [] [] t14986 = true := by
  decide +kernel
def t14985 : CertTree := (.dual 10001 [(180,p 0x5cb5a8b96940b49c524c45134618830c2),(541,p 0x5cb5a8b96940a49c4a4c44f2c418820c2),(450,p 0x172d6a2e52503cd24418820c2),(451,p 0x5cb5a852523491c318818c2)] [])
theorem t14985_ok : checkTreeNode 12 85 8 [1,4,0,0,0,3,6,7,0,2,0] [] [] t14985 = true := by
  decide +kernel
def t14984 : CertTree := (.dual 9998 [(133,p 0x5cb5a8bae5a0e2d061482913c718838c2),(267,p 0x5cb5a8bae5a0e2d0614829134618830c2),(133,p 0x5cb5a8bae520e250610829134618830c2),(1067,p 0x172d6a2e890838b1c318818c2)] [])
theorem t14984_ok : checkTreeNode 12 85 8 [1,4,0,0,7,3,6,0,0,2,0] [] [] t14984 = true := by
  decide +kernel
def t14983 : CertTree := (.dual 10003 [(556,p 0x5cb5a8bae520e21061e394824418820c2),(1111,p 0x5cb5a8baa420e21061e394824418820c2)] [])
theorem t14983_ok : checkTreeNode 12 85 8 [1,4,0,7,0,3,6,0,0,2,0] [] [] t14983 = true := by
  decide +kernel
def t14982 : CertTree := (.dual 5 [(1,p 0x2e5ad45d5210710830f34420c2104),(2,p 0x5ad6)] [])
theorem t14982_ok : checkTreeNode 12 85 8 [1,4,7,0,0,3,6,0,0,2,0] [] [] t14982 = true := by
  decide +kernel
def t14981 : CertTree := (.dual 48 [(2,p 0xb96b5175cb41c4a0c44f34518828c2),(1,p 0xb96b5175c941c420c3cd2c418820c2),(2,p 0xb96b5175c841c420c3cd24418820c2),(3,p 0x5cb5a8ba2420e34b1c318818c2),(1,p 0x2e5ad42108162108),(15,p 0x5ad6)] [])
theorem t14981_ok : checkTreeNode 12 85 8 [1,4,0,0,0,3,6,0,0,2,0] [7] [] t14981 = true := by
  decide +kernel
def t14980 : CertTree := (.conflictDup 4 6 9 11)
theorem t14980_ok : checkTreeNode 12 85 8 [1,4,0,0,6,3,0,0,0,2,7] [] [] t14980 = true := by
  decide +kernel
def t14979 : CertTree := (.conflictDup 4 6 8 10)
theorem t14979_ok : checkTreeNode 12 85 8 [1,4,0,0,6,3,0,0,7,2,0] [] [] t14979 = true := by
  decide +kernel
def t14978 : CertTree := (.dual 5 [(1,p 0x5cb5a8b94941120e60e728d24418818c2),(2,p 0x5ad6)] [])
theorem t14978_ok : checkTreeNode 12 85 8 [1,4,0,0,6,3,0,7,0,2,0] [] [] t14978 = true := by
  decide +kernel
def t14977 : CertTree := (.dual 9998 [(133,p 0x5cb5a8bae5a0e2d061482913c718838c2),(267,p 0x5cb5a8bae5a0e2d0614829134618830c2),(133,p 0x5cb5a8bae520e250610829134618830c2),(1067,p 0x172d6a2e890838b1c318818c2)] [])
theorem t14977_ok : checkTreeNode 12 85 8 [1,4,0,0,6,3,7,0,0,2,0] [] [] t14977 = true := by
  decide +kernel
def t14976 : CertTree := (.dual 10 [(1,p 0x5cb5a8baea90730839439c834518828c2),(1,p 0x5cb5a8aa239ce)] [])
theorem t14976_ok : checkTreeNode 12 85 8 [1,4,0,7,6,3,0,0,0,2,0] [] [] t14976 = true := by
  decide +kernel
def t14975 : CertTree := (.dual 5 [(1,p 0x2e5ad45d544839839ca34420c2104),(2,p 0x5ad6)] [])
theorem t14975_ok : checkTreeNode 12 85 8 [1,4,7,0,6,3,0,0,0,2,0] [] [] t14975 = true := by
  decide +kernel
def t14974 : CertTree := (.dual 48 [(2,p 0xb96b5175d724e610728f34518828c2),(1,p 0xb96b5175d320e60e728d2c418820c2),(2,p 0xb96b5175d120e60e728d24418820c2),(3,p 0x5cb5a8ba288e730b1c318818c2),(1,p 0x2e5ad444739c2108),(15,p 0x5ad6)] [])
theorem t14974_ok : checkTreeNode 12 85 8 [1,4,0,0,6,3,0,0,0,2,0] [7] [] t14974 = true := by
  decide +kernel
def t14973 : CertTree := (.branch false t29440 [(2,t29441),(4,t29442),(6,t29443),(7,t29444),(8,t29445)])
theorem t14973_ok : checkTreeNode 12 85 8 [1,4,0,6,0,3,0,0,0,2,7] [] [] t14973 = true := by
  dsimp only [t14973, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t29440_ok,t29441_ok,t29442_ok,t29443_ok,t29444_ok,t29445_ok]
  decide +kernel
def t14972 : CertTree := (.dual 10002 [(1667,p 0x5cb5a85ad25d120e61e314824418820c2),(1666,p 0xb96b50739c294a)] [])
theorem t14972_ok : checkTreeNode 12 85 8 [1,4,0,6,0,3,0,0,7,2,0] [] [] t14972 = true := by
  decide +kernel
def t14971 : CertTree := (.dual 5 [(1,p 0x5cb5a8b94941120e61e314824418818c2),(2,p 0x5ad6)] [])
theorem t14971_ok : checkTreeNode 12 85 8 [1,4,0,6,0,3,0,7,0,2,0] [] [] t14971 = true := by
  decide +kernel
def t14970 : CertTree := (.dual 10003 [(556,p 0x5cb5a8bae520e21061e394824418820c2),(1111,p 0x5cb5a8baa420e21061e394824418820c2)] [])
theorem t14970_ok : checkTreeNode 12 85 8 [1,4,0,6,0,3,7,0,0,2,0] [] [] t14970 = true := by
  decide +kernel
def t14969 : CertTree := (.dual 10 [(1,p 0x5cb5a8baea90730839439c834518828c2),(1,p 0x5cb5a8aa239ce)] [])
theorem t14969_ok : checkTreeNode 12 85 8 [1,4,0,6,7,3,0,0,0,2,0] [] [] t14969 = true := by
  decide +kernel
def t14968 : CertTree := (.dual 48 [(2,p 0x5cb5a8baeb9273111ca40c51852882942),(1,p 0x172d6a2eba641cc3c62902946),(2,p 0xb96b5175d120e61e3148),(3,p 0xb96b5174511ce61a2948),(1,p 0x2e5ad444739c294a),(15,p 0x5ad6)] [])
theorem t14968_ok : checkTreeNode 12 85 8 [1,4,7,6,0,3,0,0,0,2,0] [] [] t14968 = true := by
  decide +kernel
def t14967 : CertTree := (.dual 48 [(2,p 0xb96b5175d724e622394834518828c2),(1,p 0xb96b5175d320e61e31482c418820c2),(2,p 0xb96b5175d120e61e314824418820c2),(3,p 0xb96b5174511ce61a29481c318818c2),(1,p 0x2e5ad444739c294a),(15,p 0x5ad6)] [])
theorem t14967_ok : checkTreeNode 12 85 8 [1,4,0,6,0,3,0,0,0,2,0] [7] [] t14967 = true := by
  decide +kernel
def t7064 : CertTree := (.dual 10 [(1,p 0xb96b50b5a4a94838f3cb24418820c2),(1,p 0xb96b50b5a4a90838f3cb24318818c2),(2,p 0x5cb5a86962108)] [])
theorem t7064_ok : checkTreeNode 12 85 7 [1,4,0,0,0,0,3,0,6,2,0] [] [] t7064 = true := by
  decide +kernel
def t7063 : CertTree := (.dual 8 [(1,p 0xb96b5172d2814939144d2c418820c2),(1,p 0x172d6a1a59218c6)] [])
theorem t7063_ok : checkTreeNode 12 85 7 [1,4,0,0,0,0,3,6,0,2,0] [] [] t7063 = true := by
  decide +kernel
def t7062 : CertTree := (.branch false t15057 [(2,t15058),(3,t15059),(4,t15060),(7,t15061),(8,t15062),(10,t15063)])
theorem t7062_ok : checkTreeNode 12 85 7 [1,4,0,0,0,6,3,0,0,2,0] [] [] t7062 = true := by
  dsimp only [t7062, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t15057_ok,t15058_ok,t15059_ok,t15060_ok,t15061_ok,t15062_ok,t15063_ok]
  decide +kernel
def t7061 : CertTree := (.branch false t15050 [(2,t15051),(3,t15052),(5,t15053),(7,t15054),(8,t15055),(10,t15056)])
theorem t7061_ok : checkTreeNode 12 85 7 [1,4,0,0,6,0,3,0,0,2,0] [] [] t7061 = true := by
  dsimp only [t7061, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t15050_ok,t15051_ok,t15052_ok,t15053_ok,t15054_ok,t15055_ok,t15056_ok]
  decide +kernel
def t7060 : CertTree := (.dual 7 [(1,p 0xb96b51754a41c89e39482c418820c2)] [])
theorem t7060_ok : checkTreeNode 12 85 7 [1,4,0,6,0,0,3,0,0,2,0] [] [] t7060 = true := by
  decide +kernel
def t7059 : CertTree := (.dual 10003 [(488,p 0xb96b5175cb41c9a278c41852082902),(244,p 0xb96b51754a41c89e58841842082102),(488,p 0xb96b51744841c79e58841842082102),(975,p 0xb96b51544841c7962108)] [])
theorem t7059_ok : checkTreeNode 12 85 7 [1,4,6,0,0,0,3,0,0,2,0] [] [] t7059 = true := by
  decide +kernel
def t7058 : CertTree := (.dual 48 [(2,p 0x172d6a2eb96839344f34518828c2),(1,p 0x172d6a2eb9283913cd2c418820c2),(2,p 0x172d6a2eb9083913cd24418820c2),(3,p 0x172d6a2e890838f34b1c318818c2),(1,p 0xb96b5084206962108),(15,p 0x5ad6)] [])
theorem t7058_ok : checkTreeNode 12 85 7 [1,4,0,0,0,0,3,0,0,2,0] [6] [] t7058 = true := by
  decide +kernel
def t7023 : CertTree := (.dual 9999 [(476,p 0xb96b50b5a4baa41cc3cf24418820c2),(476,p 0xb96b50b5a4ba241cc3cd24418820c2),(1429,p 0xb96b50b5a499e39cc34b1c318818c2),(476,p 0xb96b5111ce7162108),(476,p 0xb96b50739c2108)] [])
theorem t7023_ok : checkTreeNode 12 85 7 [1,4,0,0,0,3,0,0,6,2,0] [] [] t7023 = true := by
  decide +kernel
def t7022 : CertTree := (.branch false t14988 [(2,t14989),(3,t14990),(4,t14991),(6,t14992),(8,t14993),(10,t14994)])
theorem t7022_ok : checkTreeNode 12 85 7 [1,4,0,0,0,3,0,6,0,2,0] [] [] t7022 = true := by
  dsimp only [t7022, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t14988_ok,t14989_ok,t14990_ok,t14991_ok,t14992_ok,t14993_ok,t14994_ok]
  decide +kernel
def t7021 : CertTree := (.branch false t14981 [(2,t14982),(3,t14983),(4,t14984),(7,t14985),(8,t14986),(10,t14987)])
theorem t7021_ok : checkTreeNode 12 85 7 [1,4,0,0,0,3,6,0,0,2,0] [] [] t7021 = true := by
  dsimp only [t7021, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t14981_ok,t14982_ok,t14983_ok,t14984_ok,t14985_ok,t14986_ok,t14987_ok]
  decide +kernel
def t7020 : CertTree := (.branch false t14974 [(2,t14975),(3,t14976),(6,t14977),(7,t14978),(8,t14979),(10,t14980)])
theorem t7020_ok : checkTreeNode 12 85 7 [1,4,0,0,6,3,0,0,0,2,0] [] [] t7020 = true := by
  dsimp only [t7020, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t14974_ok,t14975_ok,t14976_ok,t14977_ok,t14978_ok,t14979_ok,t14980_ok]
  decide +kernel
def t7019 : CertTree := (.branch false t14967 [(2,t14968),(4,t14969),(6,t14970),(7,t14971),(8,t14972),(10,t14973)])
theorem t7019_ok : checkTreeNode 12 85 7 [1,4,0,6,0,3,0,0,0,2,0] [] [] t7019 = true := by
  dsimp only [t7019, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t14967_ok,t14968_ok,t14969_ok,t14970_ok,t14971_ok,t14972_ok,t14973_ok]
  decide +kernel
end Pure12L85
