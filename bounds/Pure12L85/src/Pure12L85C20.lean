import Pure12L85C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000

namespace Pure12L85
open LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge
open LeapsInBounds.Golomb
def t202981 : CertTree := (.conflictDup 1 4 7 10)
theorem t202981_ok : checkTreeNode 12 85 15 [1,5,12,8,0,3,7,14,2,9,4] [] [] t202981 = true := by
  decide +kernel
def t202980 : CertTree := (.conflictDup 1 3 4 6)
theorem t202980_ok : checkTreeNode 12 85 15 [1,5,12,8,14,3,7,0,2,9,4] [] [] t202980 = true := by
  decide +kernel
def t202979 : CertTree := (.dual 48 [(2,p 0x172d071283111ca40c51852882942),(1,p 0x5c941c420c3c62902946),(2,p 0x2e420e21061e3148),(3,p 0x1121071a2948),(1,p 0x8420294a)] [])
theorem t202979_ok : checkTreeNode 12 85 15 [1,5,12,8,0,3,7,0,2,9,4] [14] [] t202979 = true := by
  decide +kernel
def t189978 : CertTree := (.branch false t202979 [(4,t202980),(7,t202981)])
theorem t189978_ok : checkTreeNode 12 85 14 [1,5,12,8,0,3,7,0,2,9,4] [] [] t189978 = true := by
  dsimp only [t189978, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t202979_ok,t202980_ok,t202981_ok]
  decide +kernel
def t163961 : CertTree := (.dual 48 [(2,p 0x22394834518828c2),(1,p 0x1e31482c418820c2),(2,p 0x1e314824418820c2),(3,p 0x1a29481c318818c2),(1,p 0x294a)] [])
theorem t163961_ok : checkTreeNode 12 85 13 [1,5,0,8,0,3,7,12,2,9,4] [] [] t163961 = true := by
  decide +kernel
def t163960 : CertTree := (.conflictDup 4 6 8 11)
theorem t163960_ok : checkTreeNode 12 85 13 [1,5,0,8,12,3,7,0,2,9,4] [] [] t163960 = true := by
  decide +kernel
def t163959 : CertTree := (.advance 9 11 t189978)
theorem t163959_ok : checkTreeNode 12 85 13 [1,5,12,8,0,3,7,0,2,9,4] [] [] t163959 = true := by
  dsimp only [t163959, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t189978_ok]
  decide +kernel
def t163958 : CertTree := (.dual 48 [(2,p 0x2e5a0e250622394834518828c2),(1,p 0x2e4a0e21061e31482c418820c2),(2,p 0x2e420e21061e314824418820c2),(3,p 0x1121071a29481c318818c2),(1,p 0x8420294a)] [])
theorem t163958_ok : checkTreeNode 12 85 13 [1,5,0,8,0,3,7,0,2,9,4] [12] [] t163958 = true := by
  decide +kernel
def t126513 : CertTree := (.branch false t163958 [(2,t163959),(4,t163960),(7,t163961)])
theorem t126513_ok : checkTreeNode 12 85 12 [1,5,0,8,0,3,7,0,2,9,4] [] [] t126513 = true := by
  dsimp only [t126513, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t163958_ok,t163959_ok,t163960_ok,t163961_ok]
  decide +kernel
def t89479 : CertTree := (.conflictDup 6 8 8 11)
theorem t89479_ok : checkTreeNode 12 85 11 [1,6,0,0,0,3,5,10,2,9,4] [] [] t89479 = true := by
  decide +kernel
def t89478 : CertTree := (.conflictDup 4 6 9 11)
theorem t89478_ok : checkTreeNode 12 85 11 [1,6,0,0,10,3,5,0,2,9,4] [] [] t89478 = true := by
  decide +kernel
def t89477 : CertTree := (.dual 10003 [(1429,p 0x2a4a0e25061e394824418820c2),(1428,p 0x529418c6)] [])
theorem t89477_ok : checkTreeNode 12 85 11 [1,6,0,10,0,3,5,0,2,9,4] [] [] t89477 = true := by
  decide +kernel
def t89476 : CertTree := (.dual 2 [(1,p 0x25081a2108),(1,p 0x2108)] [])
theorem t89476_ok : checkTreeNode 12 85 11 [1,6,10,0,0,3,5,0,2,9,4] [] [] t89476 = true := by
  decide +kernel
def t89475 : CertTree := (.dual 48 [(2,p 0x5cb41c4a0c44f34518828c2),(1,p 0x5c941c420c3cd2c418820c2),(2,p 0x5c841c420c3cd24418820c2),(3,p 0x22420e34b1c318818c2),(1,p 0x2108162108)] [])
theorem t89475_ok : checkTreeNode 12 85 11 [1,6,0,0,0,3,5,0,2,9,4] [10] [] t89475 = true := by
  decide +kernel
def t89474 : CertTree := (.dual 10 [(1,p 0x1320e61a314824418820c2),(1,p 0x1320e61a314824318818c2)] [])
theorem t89474_ok : checkTreeNode 12 85 11 [1,5,0,8,0,3,0,10,2,7,4] [] [] t89474 = true := by
  decide +kernel
def t89473 : CertTree := (.conflictDup 5 7 8 11)
theorem t89473_ok : checkTreeNode 12 85 11 [1,5,0,8,0,3,10,0,2,7,4] [] [] t89473 = true := by
  decide +kernel
def t89472 : CertTree := (.conflictDup 4 6 8 11)
theorem t89472_ok : checkTreeNode 12 85 11 [1,5,0,8,10,3,0,0,2,7,4] [] [] t89472 = true := by
  decide +kernel
def t89471 : CertTree := (.dual 10001 [(1667,p 0x55120e61a3148),(1666,p 0x113c7398314a)] [])
theorem t89471_ok : checkTreeNode 12 85 11 [1,5,10,8,0,3,0,0,2,7,4] [] [] t89471 = true := by
  decide +kernel
def t89470 : CertTree := (.dual 48 [(2,p 0x5d724e622394834518828c2),(1,p 0x5d320e61e31482c418820c2),(2,p 0x5d120e61e314824418820c2),(3,p 0x4511ce61a29481c318818c2),(1,p 0x44739c294a)] [])
theorem t89470_ok : checkTreeNode 12 85 11 [1,5,0,8,0,3,0,0,2,7,4] [10] [] t89470 = true := by
  decide +kernel
def t89469 : CertTree := (.advance 8 10 t126513)
theorem t89469_ok : checkTreeNode 12 85 11 [1,5,0,8,0,3,7,0,2,9,4] [] [] t89469 = true := by
  dsimp only [t89469, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t126513_ok]
  decide +kernel
def t53536 : CertTree := (.branch false t89475 [(2,t89476),(3,t89477),(4,t89478),(7,t89479)])
theorem t53536_ok : checkTreeNode 12 85 10 [1,6,0,0,0,3,5,0,2,9,4] [] [] t53536 = true := by
  dsimp only [t53536, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t89475_ok,t89476_ok,t89477_ok,t89478_ok,t89479_ok]
  decide +kernel
def t53535 : CertTree := (.dual 48 [(2,p 0xb96a48b5205a8e44f34518828c2),(1,p 0x5cb5245a903cd2c418820c2),(2,p 0x5cb5245a903cd24418820c2),(3,p 0x2e5a9234b1c318818c2),(1,p 0x2d4a162108)] [])
theorem t53535_ok : checkTreeNode 12 85 10 [1,6,0,0,0,3,5,9,2,0,4] [] [] t53535 = true := by
  decide +kernel
def t53534 : CertTree := (.dual 9996 [(169,p 0x172d492e5a0e2d061682933c718838c2),(112,p 0x172d492e5a0e2d061482933c718838c2),(168,p 0x172d492e5a0e2d061482913c618830c2),(1180,p 0x5cb524890838b1c318818c2),(56,p 0x1729491218c6)] [])
theorem t53534_ok : checkTreeNode 12 85 10 [1,6,0,0,9,3,5,0,2,0,4] [] [] t53534 = true := by
  decide +kernel
def t53533 : CertTree := (.dual 10004 [(286,p 0x172d492e5a0e2d062639483c718838c2),(857,p 0x172d492a4a0e25061e394824418820c2),(571,p 0xa52818c6)] [])
theorem t53533_ok : checkTreeNode 12 85 10 [1,6,0,9,0,3,5,0,2,0,4] [] [] t53533 = true := by
  decide +kernel
def t53532 : CertTree := (.dual 8 [(1,p 0x172d49264a0e25061e68841842082102),(1,p 0xb96a4894207922106)] [])
theorem t53532_ok : checkTreeNode 12 85 10 [1,6,9,0,0,3,5,0,2,0,4] [] [] t53532 = true := by
  decide +kernel
def t53531 : CertTree := (.dual 48 [(2,p 0x2e5a925cb41c4a0c44f34518828c2),(1,p 0x2e5a925c941c420c3cd2c418820c2),(2,p 0x2e5a925c841c420c3cd24418820c2),(3,p 0x172d4922420e34b1c318818c2),(1,p 0x5a942108162108)] [])
theorem t53531_ok : checkTreeNode 12 85 10 [1,6,0,0,0,3,5,0,2,0,4] [9] [] t53531 = true := by
  decide +kernel
def t53530 : CertTree := (.dual 10 [(1,p 0x1320e61a314824418820c2),(1,p 0x1320e61a314824318818c2),(2,p 0x294a)] [])
theorem t53530_ok : checkTreeNode 12 85 10 [1,6,0,5,0,3,0,9,2,8,4] [] [] t53530 = true := by
  decide +kernel
def t53529 : CertTree := (.conflictDup 5 7 9 11)
theorem t53529_ok : checkTreeNode 12 85 10 [1,6,0,5,0,3,9,0,2,8,4] [] [] t53529 = true := by
  decide +kernel
def t53528 : CertTree := (.conflictDup 4 6 9 11)
theorem t53528_ok : checkTreeNode 12 85 10 [1,6,0,5,9,3,0,0,2,8,4] [] [] t53528 = true := by
  decide +kernel
def t53527 : CertTree := (.conflictDup 2 4 8 11)
theorem t53527_ok : checkTreeNode 12 85 10 [1,6,9,5,0,3,0,0,2,8,4] [] [] t53527 = true := by
  decide +kernel
def t53526 : CertTree := (.dual 48 [(2,p 0x5d724e622394834518828c2),(1,p 0x5d320e61e31482c418820c2),(2,p 0x5d120e61e314824418820c2),(3,p 0x4511ce61a29481c318818c2),(1,p 0x44739c294a)] [])
theorem t53526_ok : checkTreeNode 12 85 10 [1,6,0,5,0,3,0,0,2,8,4] [9] [] t53526 = true := by
  decide +kernel
def t53525 : CertTree := (.conflictDup 5 7 8 10)
theorem t53525_ok : checkTreeNode 12 85 10 [1,6,0,5,0,3,8,0,2,9,4] [] [] t53525 = true := by
  decide +kernel
def t53524 : CertTree := (.conflictDup 5 7 7 9)
theorem t53524_ok : checkTreeNode 12 85 10 [1,6,0,5,0,3,8,9,2,0,4] [] [] t53524 = true := by
  decide +kernel
def t53523 : CertTree := (.dual 10005 [(667,p 0xb96a4972d0716830941442083c718838c2),(3333,p 0x5294)] [])
theorem t53523_ok : checkTreeNode 12 85 10 [1,6,0,5,9,3,8,0,2,0,4] [] [] t53523 = true := by
  decide +kernel
def t53522 : CertTree := (.dual 4 [(1,p 0xb96a49325071e2948)] [])
theorem t53522_ok : checkTreeNode 12 85 10 [1,6,9,5,0,3,8,0,2,0,4] [] [] t53522 = true := by
  decide +kernel
def t53521 : CertTree := (.dual 48 [(2,p 0x172d492e5a0e250622394834518828c2),(1,p 0x172d492e4a0e21061e31482c418820c2),(2,p 0x172d492e420e21061e314824418820c2),(3,p 0xb96a49121071a29481c318818c2),(1,p 0x16a508420294a)] [])
theorem t53521_ok : checkTreeNode 12 85 10 [1,6,0,5,0,3,8,0,2,0,4] [9] [] t53521 = true := by
  decide +kernel
def t53520 : CertTree := (.branch false t89470 [(2,t89471),(4,t89472),(6,t89473),(7,t89474)])
theorem t53520_ok : checkTreeNode 12 85 10 [1,5,0,8,0,3,0,0,2,7,4] [] [] t53520 = true := by
  dsimp only [t53520, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t89470_ok,t89471_ok,t89472_ok,t89473_ok,t89474_ok]
  decide +kernel
def t53519 : CertTree := (.advance 5 7 t89469)
theorem t53519_ok : checkTreeNode 12 85 10 [1,5,0,8,0,3,7,0,2,9,4] [] [] t53519 = true := by
  dsimp only [t53519, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t89469_ok]
  decide +kernel
def t53518 : CertTree := (.dual 48 [(2,p 0x5cb5245a902d4722394834518828c2),(1,p 0x2e5a922d481e31482c418820c2),(2,p 0x2e5a922d481e314824418820c2),(3,p 0x172d491a29481c318818c2),(1,p 0xb528294a)] [])
theorem t53518_ok : checkTreeNode 12 85 10 [1,5,0,8,0,3,7,9,2,0,4] [] [] t53518 = true := by
  decide +kernel
def t53517 : CertTree := (.dual 10005 [(667,p 0xb96a4972d0716830941442083c718838c2),(3333,p 0x5294)] [])
theorem t53517_ok : checkTreeNode 12 85 10 [1,5,0,8,9,3,7,0,2,0,4] [] [] t53517 = true := by
  decide +kernel
def t53516 : CertTree := (.dual 4 [(1,p 0xb96a49325071e2948)] [])
theorem t53516_ok : checkTreeNode 12 85 10 [1,5,9,8,0,3,7,0,2,0,4] [] [] t53516 = true := by
  decide +kernel
def t53515 : CertTree := (.dual 48 [(2,p 0x172d492e5a0e250622394834518828c2),(1,p 0x172d492e4a0e21061e31482c418820c2),(2,p 0x172d492e420e21061e314824418820c2),(3,p 0xb96a49121071a29481c318818c2),(1,p 0x16a508420294a)] [])
theorem t53515_ok : checkTreeNode 12 85 10 [1,5,0,8,0,3,7,0,2,0,4] [9] [] t53515 = true := by
  decide +kernel
def t53514 : CertTree := (.dual 10 [(1,p 0x1320e61a314824418820c2),(1,p 0x1320e61a314824318818c2),(2,p 0x294a)] [])
theorem t53514_ok : checkTreeNode 12 85 10 [1,5,0,7,0,3,0,9,2,8,4] [] [] t53514 = true := by
  decide +kernel
def t53513 : CertTree := (.conflictDup 5 7 9 11)
theorem t53513_ok : checkTreeNode 12 85 10 [1,5,0,7,0,3,9,0,2,8,4] [] [] t53513 = true := by
  decide +kernel
def t53512 : CertTree := (.conflictDup 4 6 9 11)
theorem t53512_ok : checkTreeNode 12 85 10 [1,5,0,7,9,3,0,0,2,8,4] [] [] t53512 = true := by
  decide +kernel
def t53511 : CertTree := (.conflictDup 1 3 8 11)
theorem t53511_ok : checkTreeNode 12 85 10 [1,5,9,7,0,3,0,0,2,8,4] [] [] t53511 = true := by
  decide +kernel
def t53510 : CertTree := (.dual 48 [(2,p 0x5d724e622394834518828c2),(1,p 0x5d320e61e31482c418820c2),(2,p 0x5d120e61e314824418820c2),(3,p 0x4511ce61a29481c318818c2),(1,p 0x44739c294a)] [])
theorem t53510_ok : checkTreeNode 12 85 10 [1,5,0,7,0,3,0,0,2,8,4] [9] [] t53510 = true := by
  decide +kernel
def t53509 : CertTree := (.conflictDup 5 7 8 10)
theorem t53509_ok : checkTreeNode 12 85 10 [1,5,0,7,0,3,8,0,2,9,4] [] [] t53509 = true := by
  decide +kernel
def t53508 : CertTree := (.conflictDup 5 7 7 9)
theorem t53508_ok : checkTreeNode 12 85 10 [1,5,0,7,0,3,8,9,2,0,4] [] [] t53508 = true := by
  decide +kernel
def t53507 : CertTree := (.dual 10005 [(667,p 0xb96a4972d0716830941442083c718838c2),(3333,p 0x5294)] [])
theorem t53507_ok : checkTreeNode 12 85 10 [1,5,0,7,9,3,8,0,2,0,4] [] [] t53507 = true := by
  decide +kernel
def t53506 : CertTree := (.dual 4 [(1,p 0xb96a49325071e2948)] [])
theorem t53506_ok : checkTreeNode 12 85 10 [1,5,9,7,0,3,8,0,2,0,4] [] [] t53506 = true := by
  decide +kernel
def t53505 : CertTree := (.dual 48 [(2,p 0x172d492e5a0e250622394834518828c2),(1,p 0x172d492e4a0e21061e31482c418820c2),(2,p 0x172d492e420e21061e314824418820c2),(3,p 0xb96a49121071a29481c318818c2),(1,p 0x16a508420294a)] [])
theorem t53505_ok : checkTreeNode 12 85 10 [1,5,0,7,0,3,8,0,2,0,4] [9] [] t53505 = true := by
  decide +kernel
def t28491 : CertTree := (.branch false t53531 [(2,t53532),(3,t53533),(4,t53534),(7,t53535),(9,t53536)])
theorem t28491_ok : checkTreeNode 12 85 9 [1,6,0,0,0,3,5,0,2,0,4] [] [] t28491 = true := by
  dsimp only [t28491, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t53531_ok,t53532_ok,t53533_ok,t53534_ok,t53535_ok,t53536_ok]
  decide +kernel
def t28490 : CertTree := (.branch false t53526 [(2,t53527),(4,t53528),(6,t53529),(7,t53530)])
theorem t28490_ok : checkTreeNode 12 85 9 [1,6,0,5,0,3,0,0,2,8,4] [] [] t28490 = true := by
  dsimp only [t28490, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t53526_ok,t53527_ok,t53528_ok,t53529_ok,t53530_ok]
  decide +kernel
def t28489 : CertTree := (.dual 9997 [(333,p 0x172d4916a4172ce626414834618830c2),(1000,p 0x172d4916a41320e61a314824418820c2),(667,p 0xa528294a)] [])
theorem t28489_ok : checkTreeNode 12 85 9 [1,6,0,5,0,3,0,8,2,0,4] [] [] t28489 = true := by
  decide +kernel
def t28488 : CertTree := (.branch false t53521 [(2,t53522),(4,t53523),(7,t53524),(9,t53525)])
theorem t28488_ok : checkTreeNode 12 85 9 [1,6,0,5,0,3,8,0,2,0,4] [] [] t28488 = true := by
  dsimp only [t28488, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t53521_ok,t53522_ok,t53523_ok,t53524_ok,t53525_ok]
  decide +kernel
def t28487 : CertTree := (.dual 10003 [(667,p 0x172d492ea92730939439c834618830c2),(222,p 0x5cb52499e39cc24318818c2),(1111,p 0xb96a4933c739818c6)] [])
theorem t28487_ok : checkTreeNode 12 85 9 [1,6,0,5,8,3,0,0,2,0,4] [] [] t28487 = true := by
  decide +kernel
def t28486 : CertTree := (.dual 10000 [(94,p 0x172d492e992730f1ca40e51862883142),(1132,p 0x5cb524ba641cc3c62902946),(661,p 0x2e5a924511ce61a2948)] [])
theorem t28486_ok : checkTreeNode 12 85 9 [1,6,8,5,0,3,0,0,2,0,4] [] [] t28486 = true := by
  decide +kernel
def t28485 : CertTree := (.dual 48 [(2,p 0x2e5a925d724e622394834518828c2),(1,p 0x2e5a925d320e61e31482c418820c2),(2,p 0x2e5a925d120e61e314824418820c2),(3,p 0x2e5a924511ce61a29481c318818c2),(1,p 0x5a9444739c294a)] [])
theorem t28485_ok : checkTreeNode 12 85 9 [1,6,0,5,0,3,0,0,2,0,4] [8] [] t28485 = true := by
  decide +kernel
def t28484 : CertTree := (.dual 4 [(1,p 0x2241cc34d24318818c2)] [])
theorem t28484_ok : checkTreeNode 12 85 9 [1,5,0,0,0,3,0,8,2,7,4] [] [] t28484 = true := by
  decide +kernel
def t28483 : CertTree := (.conflictDup 5 7 9 11)
theorem t28483_ok : checkTreeNode 12 85 9 [1,5,0,0,0,3,8,0,2,7,4] [] [] t28483 = true := by
  decide +kernel
def t28482 : CertTree := (.conflictDup 4 6 9 11)
theorem t28482_ok : checkTreeNode 12 85 9 [1,5,0,0,8,3,0,0,2,7,4] [] [] t28482 = true := by
  decide +kernel
def t28481 : CertTree := (.advance 8 10 t53520)
theorem t28481_ok : checkTreeNode 12 85 9 [1,5,0,8,0,3,0,0,2,7,4] [] [] t28481 = true := by
  dsimp only [t28481, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t53520_ok]
  decide +kernel
def t28480 : CertTree := (.conflictDup 1 3 8 11)
theorem t28480_ok : checkTreeNode 12 85 9 [1,5,8,0,0,3,0,0,2,7,4] [] [] t28480 = true := by
  decide +kernel
def t28479 : CertTree := (.dual 48 [(2,p 0xbae49cc44f34518828c2),(1,p 0xba641cc3cd2c418820c2),(2,p 0xba241cc3cd24418820c2),(3,p 0x8a239cc34b1c318818c2),(1,p 0x111ce7162108)] [])
theorem t28479_ok : checkTreeNode 12 85 9 [1,5,0,0,0,3,0,0,2,7,4] [8] [] t28479 = true := by
  decide +kernel
def t28478 : CertTree := (.conflictDup 5 7 8 10)
theorem t28478_ok : checkTreeNode 12 85 9 [1,5,0,0,0,3,7,0,2,8,4] [] [] t28478 = true := by
  decide +kernel
def t28477 : CertTree := (.conflictDup 5 7 7 9)
theorem t28477_ok : checkTreeNode 12 85 9 [1,5,0,0,0,3,7,8,2,0,4] [] [] t28477 = true := by
  decide +kernel
def t28476 : CertTree := (.dual 10002 [(244,p 0x172d492e5a0e290612828f3c618830c2),(244,p 0x172d492e5a0e250612828f34518828c2),(488,p 0x5cb524992838d1c318818c2),(487,p 0x172d4912840d1c318818c2),(488,p 0x172d4912840b1c318818c2)] [])
theorem t28476_ok : checkTreeNode 12 85 9 [1,5,0,0,8,3,7,0,2,0,4] [] [] t28476 = true := by
  decide +kernel
def t28475 : CertTree := (.branch false t53515 [(2,t53516),(4,t53517),(7,t53518),(9,t53519)])
theorem t28475_ok : checkTreeNode 12 85 9 [1,5,0,8,0,3,7,0,2,0,4] [] [] t28475 = true := by
  dsimp only [t28475, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t53515_ok,t53516_ok,t53517_ok,t53518_ok,t53519_ok]
  decide +kernel
def t28474 : CertTree := (.dual 10003 [(385,p 0x172d492e5a0e2d062678e41862083102),(384,p 0x172d49264a0e25061e68841842082102),(1154,p 0xb96a4894206922106)] [])
theorem t28474_ok : checkTreeNode 12 85 9 [1,5,8,0,0,3,7,0,2,0,4] [] [] t28474 = true := by
  decide +kernel
def t28473 : CertTree := (.dual 48 [(2,p 0x2e5a925cb41c4a0c44f34518828c2),(1,p 0x2e5a925c941c420c3cd2c418820c2),(2,p 0x2e5a925c841c420c3cd24418820c2),(3,p 0x172d4922420e34b1c318818c2),(1,p 0x5a942108162108)] [])
theorem t28473_ok : checkTreeNode 12 85 9 [1,5,0,0,0,3,7,0,2,0,4] [8] [] t28473 = true := by
  decide +kernel
def t28472 : CertTree := (.conflictDup 4 6 8 10)
theorem t28472_ok : checkTreeNode 12 85 9 [1,5,0,0,7,3,0,0,2,8,4] [] [] t28472 = true := by
  decide +kernel
def t28471 : CertTree := (.conflictDup 4 6 7 9)
theorem t28471_ok : checkTreeNode 12 85 9 [1,5,0,0,7,3,0,8,2,0,4] [] [] t28471 = true := by
  decide +kernel
def t28470 : CertTree := (.dual 10002 [(244,p 0x172d492e5a0e290612828f3c618830c2),(244,p 0x172d492e5a0e250612828f34518828c2),(488,p 0x5cb524992838d1c318818c2),(487,p 0x172d4912840d1c318818c2),(488,p 0x172d4912840b1c318818c2)] [])
theorem t28470_ok : checkTreeNode 12 85 9 [1,5,0,0,7,3,8,0,2,0,4] [] [] t28470 = true := by
  decide +kernel
def t28469 : CertTree := (.dual 10003 [(667,p 0x172d492ea92730939439c834618830c2),(222,p 0x5cb52499e39cc24318818c2),(1111,p 0xb96a4933c739818c6)] [])
theorem t28469_ok : checkTreeNode 12 85 9 [1,5,0,8,7,3,0,0,2,0,4] [] [] t28469 = true := by
  decide +kernel
def t28468 : CertTree := (.dual 16 [(1,p 0x172d492e992730939478c41862083102),(1,p 0xb96a4933c73982108),(2,p 0xb94a4933c73982108)] [])
theorem t28468_ok : checkTreeNode 12 85 9 [1,5,8,0,7,3,0,0,2,0,4] [] [] t28468 = true := by
  decide +kernel
def t28467 : CertTree := (.dual 48 [(2,p 0x2e5a925d724e610728f34518828c2),(1,p 0x2e5a925d320e60e728d2c418820c2),(2,p 0x2e5a925d120e60e728d24418820c2),(3,p 0x172d492288e730b1c318818c2),(1,p 0x5a9444739c2108)] [])
theorem t28467_ok : checkTreeNode 12 85 9 [1,5,0,0,7,3,0,0,2,0,4] [8] [] t28467 = true := by
  decide +kernel
def t28466 : CertTree := (.branch false t53510 [(2,t53511),(4,t53512),(6,t53513),(7,t53514)])
theorem t28466_ok : checkTreeNode 12 85 9 [1,5,0,7,0,3,0,0,2,8,4] [] [] t28466 = true := by
  dsimp only [t28466, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t53510_ok,t53511_ok,t53512_ok,t53513_ok,t53514_ok]
  decide +kernel
def t28465 : CertTree := (.dual 9997 [(333,p 0x172d4916a4172ce626414834618830c2),(1000,p 0x172d4916a41320e61a314824418820c2),(667,p 0xa528294a)] [])
theorem t28465_ok : checkTreeNode 12 85 9 [1,5,0,7,0,3,0,8,2,0,4] [] [] t28465 = true := by
  decide +kernel
def t28464 : CertTree := (.branch false t53505 [(2,t53506),(4,t53507),(7,t53508),(9,t53509)])
theorem t28464_ok : checkTreeNode 12 85 9 [1,5,0,7,0,3,8,0,2,0,4] [] [] t28464 = true := by
  dsimp only [t28464, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t53505_ok,t53506_ok,t53507_ok,t53508_ok,t53509_ok]
  decide +kernel
def t28463 : CertTree := (.dual 10003 [(667,p 0x172d492ea92730939439c834618830c2),(222,p 0x5cb52499e39cc24318818c2),(1111,p 0xb96a4933c739818c6)] [])
theorem t28463_ok : checkTreeNode 12 85 9 [1,5,0,7,8,3,0,0,2,0,4] [] [] t28463 = true := by
  decide +kernel
def t28462 : CertTree := (.dual 9 [(1,p 0x5cb524aa649cc3c62902946),(1,p 0x2e5a924cf1ce61a2948)] [])
theorem t28462_ok : checkTreeNode 12 85 9 [1,5,8,7,0,3,0,0,2,0,4] [] [] t28462 = true := by
  decide +kernel
def t28461 : CertTree := (.dual 48 [(2,p 0x2e5a925d724e622394834518828c2),(1,p 0x2e5a925d320e61e31482c418820c2),(2,p 0x2e5a925d120e61e314824418820c2),(3,p 0x2e5a924511ce61a29481c318818c2),(1,p 0x5a9444739c294a)] [])
theorem t28461_ok : checkTreeNode 12 85 9 [1,5,0,7,0,3,0,0,2,0,4] [8] [] t28461 = true := by
  decide +kernel
def t14368 : CertTree := (.advance 5 7 t28491)
theorem t14368_ok : checkTreeNode 12 85 8 [1,6,0,0,0,3,5,0,2,0,4] [] [] t14368 = true := by
  dsimp only [t14368, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t28491_ok]
  decide +kernel
def t14367 : CertTree := (.dual 48 [(2,p 0x2e49cc4472906962882),(1,p 0x2641cc3c62905922082),(2,p 0x2241cc3c62904922082),(3,p 0x2239cc34529038e1882),(1,p 0x39ce14a50a1082)] [])
theorem t14367_ok : checkTreeNode 12 85 8 [1,0,0,5,0,3,0,7,2,6,4] [] [] t14367 = true := by
  decide +kernel
def t14366 : CertTree := (.conflictDup 5 7 9 11)
theorem t14366_ok : checkTreeNode 12 85 8 [1,0,0,5,0,3,7,0,2,6,4] [] [] t14366 = true := by
  decide +kernel
def t14365 : CertTree := (.conflictDup 4 6 9 11)
theorem t14365_ok : checkTreeNode 12 85 8 [1,0,0,5,7,3,0,0,2,6,4] [] [] t14365 = true := by
  decide +kernel
def t14364 : CertTree := (.conflictDup 2 4 8 11)
theorem t14364_ok : checkTreeNode 12 85 8 [1,0,7,5,0,3,0,0,2,6,4] [] [] t14364 = true := by
  decide +kernel
def t14363 : CertTree := (.conflictDup 0 2 8 10)
theorem t14363_ok : checkTreeNode 12 85 8 [1,7,0,5,0,3,0,0,2,6,4] [] [] t14363 = true := by
  decide +kernel
def t14362 : CertTree := (.dual 48 [(2,p 0xbae49cc4472906962882),(1,p 0xba641cc3c62905922082),(2,p 0xba241cc3c62904922082),(3,p 0x8a239cc34529038e1882),(1,p 0x2239ce14a50a1082)] [])
theorem t14362_ok : checkTreeNode 12 85 8 [1,0,0,5,0,3,0,0,2,6,4] [7] [] t14362 = true := by
  decide +kernel
def t14361 : CertTree := (.branch false t28485 [(2,t28486),(4,t28487),(6,t28488),(7,t28489),(9,t28490)])
theorem t14361_ok : checkTreeNode 12 85 8 [1,6,0,5,0,3,0,0,2,0,4] [] [] t14361 = true := by
  dsimp only [t14361, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t28485_ok,t28486_ok,t28487_ok,t28488_ok,t28489_ok,t28490_ok]
  decide +kernel
def t14360 : CertTree := (.branch false t28479 [(2,t28480),(3,t28481),(4,t28482),(6,t28483),(7,t28484)])
theorem t14360_ok : checkTreeNode 12 85 8 [1,5,0,0,0,3,0,0,2,7,4] [] [] t14360 = true := by
  dsimp only [t14360, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t28479_ok,t28480_ok,t28481_ok,t28482_ok,t28483_ok,t28484_ok]
  decide +kernel
def t14359 : CertTree := (.dual 9999 [(1250,p 0x2e5a922d482649cc3cd2c418820c2),(208,p 0x2e5a922d482641cc3cd24318818c2),(417,p 0x5ca52469218c6)] [])
theorem t14359_ok : checkTreeNode 12 85 8 [1,5,0,0,0,3,0,7,2,0,4] [] [] t14359 = true := by
  decide +kernel
def t14358 : CertTree := (.branch false t28473 [(2,t28474),(3,t28475),(4,t28476),(7,t28477),(9,t28478)])
theorem t14358_ok : checkTreeNode 12 85 8 [1,5,0,0,0,3,7,0,2,0,4] [] [] t14358 = true := by
  dsimp only [t14358, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t28473_ok,t28474_ok,t28475_ok,t28476_ok,t28477_ok,t28478_ok]
  decide +kernel
def t14357 : CertTree := (.branch false t28467 [(2,t28468),(3,t28469),(6,t28470),(7,t28471),(9,t28472)])
theorem t14357_ok : checkTreeNode 12 85 8 [1,5,0,0,7,3,0,0,2,0,4] [] [] t14357 = true := by
  dsimp only [t14357, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t28467_ok,t28468_ok,t28469_ok,t28470_ok,t28471_ok,t28472_ok]
  decide +kernel
def t14356 : CertTree := (.branch false t28461 [(2,t28462),(4,t28463),(6,t28464),(7,t28465),(9,t28466)])
theorem t14356_ok : checkTreeNode 12 85 8 [1,5,0,7,0,3,0,0,2,0,4] [] [] t14356 = true := by
  dsimp only [t14356, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t28461_ok,t28462_ok,t28463_ok,t28464_ok,t28465_ok,t28466_ok]
  decide +kernel
def t14355 : CertTree := (.dual 10000 [(270,p 0x2e5a925d728e62678e41862083102),(271,p 0x2e5a925d324e61e68c41842082102),(270,p 0x2e5a9255324e61e68a41842082102),(946,p 0xb96a4933c73986922106),(270,p 0x2e52924cf1ce61a2108)] [])
theorem t14355_ok : checkTreeNode 12 85 8 [1,5,7,0,0,3,0,0,2,0,4] [] [] t14355 = true := by
  decide +kernel
def t14354 : CertTree := (.dual 48 [(2,p 0x5cb524bae49cc44f34518828c2),(1,p 0x5cb524ba641cc3cd2c418820c2),(2,p 0x5cb524ba241cc3cd24418820c2),(3,p 0x5cb5248a239cc34b1c318818c2),(1,p 0x16a5111ce7162108)] [])
theorem t14354_ok : checkTreeNode 12 85 8 [1,5,0,0,0,3,0,0,2,0,4] [7] [] t14354 = true := by
  decide +kernel
def t14353 : CertTree := (.dual 9999 [(833,p 0xba649cc3cf24418820c2),(1667,p 0x99e39cc34b1c318818c2)] [])
theorem t14353_ok : checkTreeNode 12 85 8 [1,4,0,0,0,3,0,0,2,7,6] [] [] t14353 = true := by
  decide +kernel
def t14352 : CertTree := (.dual 10003 [(556,p 0x2e5a922d482649cc44d2c418820c2),(833,p 0x2e5a922d482641cc34d24418820c2),(278,p 0x2e5a922d482641cc34d24318818c2),(1666,p 0x294a)] [])
theorem t14352_ok : checkTreeNode 12 85 8 [1,4,0,0,0,3,0,7,2,0,6] [] [] t14352 = true := by
  decide +kernel
def t14351 : CertTree := (.dual 9999 [(270,p 0x2e5a925cb41c5a0c4cf3c618830c2),(811,p 0x2e5a9254941c4a0c3cf24418820c2),(541,p 0x5ca52442103491c318818c2)] [])
theorem t14351_ok : checkTreeNode 12 85 8 [1,4,0,0,0,3,7,0,2,0,6] [] [] t14351 = true := by
  decide +kernel
def t14350 : CertTree := (.dual 9999 [(104,p 0x2e5a925d72ce614729134618830c2),(625,p 0x2e5a925d528e612728f34618830c2),(417,p 0x1729492678e73091c318818c2),(2604,p 0x5294)] [])
theorem t14350_ok : checkTreeNode 12 85 8 [1,4,0,0,7,3,0,0,2,0,6] [] [] t14350 = true := by
  decide +kernel
def t14349 : CertTree := (.dual 10001 [(1111,p 0x2e5a925d324e61e39482c418820c2),(556,p 0x2e5a924cf1ce61a314824318818c2)] [])
theorem t14349_ok : checkTreeNode 12 85 8 [1,4,0,7,0,3,0,0,2,0,6] [] [] t14349 = true := by
  decide +kernel
def t14348 : CertTree := (.dual 10000 [(270,p 0x2e5a925d728e62678e41862083102),(271,p 0x2e5a925d324e61e68c41842082102),(270,p 0x2e5a9255324e61e68a41842082102),(946,p 0xb96a4933c73986922106),(270,p 0x2e52924cf1ce61a2108)] [])
theorem t14348_ok : checkTreeNode 12 85 8 [1,4,7,0,0,3,0,0,2,0,6] [] [] t14348 = true := by
  decide +kernel
def t14347 : CertTree := (.dual 48 [(2,p 0x5cb524bae49cc44f34518828c2),(1,p 0x5cb524ba641cc3cd2c418820c2),(2,p 0x5cb524ba241cc3cd24418820c2),(3,p 0x5cb5248a239cc34b1c318818c2),(1,p 0x16a5111ce7162108)] [])
theorem t14347_ok : checkTreeNode 12 85 8 [1,4,0,0,0,3,0,0,2,0,6] [7] [] t14347 = true := by
  decide +kernel
def t6654 : CertTree := (.conflictDup 5 7 8 10)
theorem t6654_ok : checkTreeNode 12 85 7 [1,0,0,0,0,3,5,0,2,6,4] [] [] t6654 = true := by
  decide +kernel
def t6653 : CertTree := (.conflictDup 5 7 7 9)
theorem t6653_ok : checkTreeNode 12 85 7 [1,0,0,0,0,3,5,6,2,0,4] [] [] t6653 = true := by
  decide +kernel
def t6652 : CertTree := (.dual 10005 [(327,p 0x2e5a925cb41c5a0c29052279e3882),(390,p 0x2e5a925cb41c520c21051e6922082),(93,p 0x2e5a9221081238e1882),(841,p 0x2d4a1238a1082),(841,p 0xa52838a1082)] [])
theorem t6652_ok : checkTreeNode 12 85 7 [1,0,0,0,6,3,5,0,2,0,4] [] [] t6652 = true := by
  decide +kernel
def t6651 : CertTree := (.dual 10000 [(288,p 0x2e5a925ca41c4a0c3c72905922082),(1058,p 0x2e5a9254941c4a0c3c72905922082),(577,p 0xb96a48529438a1082),(385,p 0x294a0a1082)] [])
theorem t6651_ok : checkTreeNode 12 85 7 [1,0,0,6,0,3,5,0,2,0,4] [] [] t6651 = true := by
  decide +kernel
def t6650 : CertTree := (.dual 10003 [(159,p 0x2e5a925cb41c5a0c4cf1c831a3082),(291,p 0x2e5a925ca41c520c3cf1883122082),(582,p 0x2e5a9254941c4a0c3cd1083122082),(793,p 0x5cb52442103c910830e1882)] [])
theorem t6650_ok : checkTreeNode 12 85 7 [1,0,6,0,0,3,5,0,2,0,4] [] [] t6650 = true := by
  decide +kernel
def t6649 : CertTree := (.advance 0 2 t14368)
theorem t6649_ok : checkTreeNode 12 85 7 [1,6,0,0,0,3,5,0,2,0,4] [] [] t6649 = true := by
  dsimp only [t6649, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t14368_ok]
  decide +kernel
def t6648 : CertTree := (.dual 48 [(2,p 0x5cb524b96838941889e6962882),(1,p 0x5cb524b92838841879a5922082),(2,p 0x5cb524b90838841879a4922082),(3,p 0x2e5a9244841c69638e1882),(1,p 0x2d4a10840b10840a1082)] [])
theorem t6648_ok : checkTreeNode 12 85 7 [1,0,0,0,0,3,5,0,2,0,4] [6] [] t6648 = true := by
  decide +kernel
def t6647 : CertTree := (.branch false t14362 [(1,t14363),(2,t14364),(4,t14365),(6,t14366),(7,t14367)])
theorem t6647_ok : checkTreeNode 12 85 7 [1,0,0,5,0,3,0,0,2,6,4] [] [] t6647 = true := by
  dsimp only [t6647, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t14362_ok,t14363_ok,t14364_ok,t14365_ok,t14366_ok,t14367_ok]
  decide +kernel
def t6646 : CertTree := (.dual 10003 [(357,p 0x2e5a922d482e49cc4462905922082),(1072,p 0x2e5a922d482641cc3c62905922082),(357,p 0x529418a50a1082),(357,p 0x529414a50a1082)] [])
theorem t6646_ok : checkTreeNode 12 85 7 [1,0,0,5,0,3,0,6,2,0,4] [] [] t6646 = true := by
  decide +kernel
def t6645 : CertTree := (.dual 10000 [(288,p 0x2e5a925ca41c4a0c3c72905922082),(1058,p 0x2e5a9254941c4a0c3c72905922082),(577,p 0xb96a48529438a1082),(385,p 0x294a0a1082)] [])
theorem t6645_ok : checkTreeNode 12 85 7 [1,0,0,5,0,3,6,0,2,0,4] [] [] t6645 = true := by
  decide +kernel
def t6644 : CertTree := (.dual 10002 [(386,p 0x2e5a925d72ce612728939069a3082),(296,p 0x2e5a925d324e60e728739069a3082),(363,p 0xb96a4933c739848a1082),(364,p 0xb96a4913c739848a1082),(364,p 0xb96a48842038a1082)] [])
theorem t6644_ok : checkTreeNode 12 85 7 [1,0,0,5,6,3,0,0,2,0,4] [] [] t6644 = true := by
  decide +kernel
def t6643 : CertTree := (.dual 16 [(1,p 0x2e5a925d324e61e394818a3122082),(1,p 0x2e5a925d320e61e314814a3122082),(1,p 0x5cb52489e39cc18a50e1882)] [])
theorem t6643_ok : checkTreeNode 12 85 7 [1,0,6,5,0,3,0,0,2,0,4] [] [] t6643 = true := by
  decide +kernel
def t6642 : CertTree := (.advance 0 2 t14361)
theorem t6642_ok : checkTreeNode 12 85 7 [1,6,0,5,0,3,0,0,2,0,4] [] [] t6642 = true := by
  dsimp only [t6642, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t14361_ok]
  decide +kernel
def t6641 : CertTree := (.dual 48 [(2,p 0x5cb524bae49cc4472906962882),(1,p 0x5cb524ba641cc3c62905922082),(2,p 0x5cb524ba241cc3c62904922082),(3,p 0x5cb5248a239cc34529038e1882),(1,p 0x2d4a2239ce14a50a1082)] [])
theorem t6641_ok : checkTreeNode 12 85 7 [1,0,0,5,0,3,0,0,2,0,4] [6] [] t6641 = true := by
  decide +kernel
def t6640 : CertTree := (.branch false t14354 [(2,t14355),(3,t14356),(4,t14357),(6,t14358),(7,t14359),(9,t14360)])
theorem t6640_ok : checkTreeNode 12 85 7 [1,5,0,0,0,3,0,0,2,0,4] [] [] t6640 = true := by
  dsimp only [t6640, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t14354_ok,t14355_ok,t14356_ok,t14357_ok,t14358_ok,t14359_ok,t14360_ok]
  decide +kernel
def t6639 : CertTree := (.branch false t14347 [(2,t14348),(3,t14349),(4,t14350),(6,t14351),(7,t14352),(9,t14353)])
theorem t6639_ok : checkTreeNode 12 85 7 [1,4,0,0,0,3,0,0,2,0,6] [] [] t6639 = true := by
  dsimp only [t6639, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t14347_ok,t14348_ok,t14349_ok,t14350_ok,t14351_ok,t14352_ok,t14353_ok]
  decide +kernel
def t6638 : CertTree := (.dual 10000 [(769,p 0xb96b50b5a4baa49cc3cf2c418820c2),(1539,p 0xb96b50b5a499e39cc34b1c318818c2)] [])
theorem t6638_ok : checkTreeNode 12 85 7 [1,4,0,0,0,3,0,0,2,6,0] [] [] t6638 = true := by
  decide +kernel
def t6637 : CertTree := (.dual 48 [(2,p 0xbae5a922d482e49cc44f34518828c2),(1,p 0xbae5a922d482641cc3cd2c418820c2),(2,p 0xbae5a922d482241cc3cd24418820c2),(3,p 0x5d72d492239cc34b1c318818c2),(1,p 0x2e5a941ce7162108),(15,p 0x5ad6)] [])
theorem t6637_ok : checkTreeNode 12 85 7 [1,4,0,0,0,3,0,6,2,0,0] [] [] t6637 = true := by
  decide +kernel
def t6636 : CertTree := (.dual 9999 [(108,p 0xbae5a925cb41c5a0c4cf3c618830c2),(215,p 0xbae5a925cb41c520c4cf3c618830c2),(107,p 0xbae5a925cb41c520c4cf34618830c2),(645,p 0xbae5a9254941c420c3cd24418820c2),(215,p 0x175cb5244a103491c318818c2),(1936,p 0x2e5294)] [])
theorem t6636_ok : checkTreeNode 12 85 7 [1,4,0,0,0,3,6,0,2,0,0] [] [] t6636 = true := by
  decide +kernel
def t6635 : CertTree := (.dual 9998 [(769,p 0xbae5a925d724e610728f34518828c2),(769,p 0x5d72d492678e730b1c318818c2),(770,p 0x2e5294)] [])
theorem t6635_ok : checkTreeNode 12 85 7 [1,4,0,0,6,3,0,0,2,0,0] [] [] t6635 = true := by
  decide +kernel
def t6634 : CertTree := (.dual 10001 [(323,p 0xbae5a925d728e626394834618830c2),(322,p 0xbae5a925d324e61e39482c418820c2),(645,p 0xbae5a925531ce61e314824418820c2)] [])
theorem t6634_ok : checkTreeNode 12 85 7 [1,4,0,6,0,3,0,0,2,0,0] [] [] t6634 = true := by
  decide +kernel
def t6633 : CertTree := (.dual 10001 [(127,p 0xbae5a925d72ce62a98e41872083902),(126,p 0xbae5a925d72ce62678c41862083102),(253,p 0xbae5a925d320e61e68a41842082102),(633,p 0xbae5a925d120e61e68841842082102),(507,p 0xbae5a9244f1ce61a2108),(3417,p 0x5ad6)] [])
theorem t6633_ok : checkTreeNode 12 85 7 [1,4,6,0,0,3,0,0,2,0,0] [] [] t6633 = true := by
  decide +kernel
def t6632 : CertTree := (.dual 48 [(2,p 0x175cb524bae49cc44f34518828c2),(1,p 0x175cb524ba641cc3cd2c418820c2),(2,p 0x175cb524ba241cc3cd24418820c2),(3,p 0x175cb5248a239cc34b1c318818c2),(1,p 0xb96a5111ce7162108),(15,p 0x5ad6)] [])
theorem t6632_ok : checkTreeNode 12 85 7 [1,4,0,0,0,3,0,0,2,0,0] [6] [] t6632 = true := by
  decide +kernel
def t2513 : CertTree := (.dual 2 [(1,p 0x133c739869248a1082)] [])
theorem t2513_ok : checkTreeNode 12 85 6 [1,0,0,0,0,3,0,0,2,5,4] [] [] t2513 = true := by
  decide +kernel
def t2512 : CertTree := (.dual 10002 [(833,p 0x5cb5245a904c939889a6922082),(834,p 0x5cb5245a9044839869a48e1882)] [])
theorem t2512_ok : checkTreeNode 12 85 6 [1,0,0,0,0,3,0,5,2,0,4] [] [] t2512 = true := by
  decide +kernel
def t2511 : CertTree := (.branch false t6648 [(1,t6649),(2,t6650),(3,t6651),(4,t6652),(7,t6653),(9,t6654)])
theorem t2511_ok : checkTreeNode 12 85 6 [1,0,0,0,0,3,5,0,2,0,4] [] [] t2511 = true := by
  dsimp only [t2511, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t6648_ok,t6649_ok,t6650_ok,t6651_ok,t6652_ok,t6653_ok,t6654_ok]
  decide +kernel
def t2510 : CertTree := (.dual 10005 [(444,p 0x5cb524bae51cc24e51e69a3082),(112,p 0x5cb524baa49cc24e51a69a3082),(777,p 0x5cb524a9e39cc1ce51a38e1882),(223,p 0x5cb52499e39cc1ce51638e1882),(111,p 0xb96a4931ce71238e1882)] [])
theorem t2510_ok : checkTreeNode 12 85 6 [1,0,0,0,5,3,0,0,2,0,4] [] [] t2510 = true := by
  decide +kernel
def t2509 : CertTree := (.branch false t6641 [(1,t6642),(2,t6643),(4,t6644),(6,t6645),(7,t6646),(9,t6647)])
theorem t2509_ok : checkTreeNode 12 85 6 [1,0,0,5,0,3,0,0,2,0,4] [] [] t2509 = true := by
  dsimp only [t2509, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t6641_ok,t6642_ok,t6643_ok,t6644_ok,t6645_ok,t6646_ok,t6647_ok]
  decide +kernel
def t2508 : CertTree := (.dual 10 [(1,p 0x5cb524ba649cc3cd1883122082),(1,p 0x5cb52499e39cc3c910830e1882)] [])
theorem t2508_ok : checkTreeNode 12 85 6 [1,0,5,0,0,3,0,0,2,0,4] [] [] t2508 = true := by
  decide +kernel
def t2507 : CertTree := (.advance 0 2 t6640)
theorem t2507_ok : checkTreeNode 12 85 6 [1,5,0,0,0,3,0,0,2,0,4] [] [] t2507 = true := by
  dsimp only [t2507, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t6640_ok]
  decide +kernel
def t2506 : CertTree := (.dual 48 [(2,p 0xb96a4975c939889e6962882),(1,p 0xb96a4974c839879a5922082),(2,p 0xb96a49744839879a4922082),(3,p 0xb96a49144739869638e1882),(1,p 0xb52888e738b10840a1082)] [])
theorem t2506_ok : checkTreeNode 12 85 6 [1,0,0,0,0,3,0,0,2,0,4] [5] [] t2506 = true := by
  decide +kernel
def t2505 : CertTree := (.branch false t6632 [(2,t6633),(3,t6634),(4,t6635),(6,t6636),(7,t6637),(9,t6638),(10,t6639)])
theorem t2505_ok : checkTreeNode 12 85 6 [1,4,0,0,0,3,0,0,2,0,0] [] [] t2505 = true := by
  dsimp only [t2505, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t6632_ok,t6633_ok,t6634_ok,t6635_ok,t6636_ok,t6637_ok,t6638_ok,t6639_ok]
  decide +kernel
def t773 : CertTree := (.branch false t2506 [(1,t2507),(2,t2508),(3,t2509),(4,t2510),(6,t2511),(7,t2512),(9,t2513)])
theorem t773_ok : checkTreeNode 12 85 5 [1,0,0,0,0,3,0,0,2,0,4] [] [] t773 = true := by
  dsimp only [t773, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t2506_ok,t2507_ok,t2508_ok,t2509_ok,t2510_ok,t2511_ok,t2512_ok,t2513_ok]
  decide +kernel
def t772 : CertTree := (.dual 10004 [(455,p 0x172d6a16b49754a39879e6922082),(454,p 0x172d6a16b4953c739869a48e1882),(455,p 0x172d6a16b4953c739869648e1882),(151,p 0x172d6a16b4953c739869248a1082),(758,p 0x172d6a16b4933c739869248a1082),(151,p 0x172d6a16b4933c739869238a1082),(303,p 0x172d6a16b4913c739869238a1082),(152,p 0x172d6a16b4913c739859238a1082),(303,p 0x5cb5a85ad23c739859238a1082)] [])
theorem t772_ok : checkTreeNode 12 85 5 [1,0,0,0,0,3,0,0,2,4,0] [] [] t772 = true := by
  decide +kernel
def t771 : CertTree := (.dual 10003 [(357,p 0x175cb5245a905c939889a5922082),(1072,p 0x175cb5245a904c839879a5922082),(357,p 0x2e529418a50a1082),(357,p 0x2e529414a50a1082)] [])
theorem t771_ok : checkTreeNode 12 85 5 [1,0,0,0,0,3,0,4,2,0,0] [] [] t771 = true := by
  decide +kernel
def t770 : CertTree := (.dual 10002 [(6,p 0x175cb524b96838b418a9e79a3082),(177,p 0x175cb524b96838b41899e79a3082),(6,p 0x175cb524b96838b41899e6922082),(865,p 0x175cb524a92838941879e4922082),(384,p 0xbae5a924c841c79248e1882),(143,p 0x2eb96a48842079238e1882),(418,p 0x175cb52459238a1082)] [])
theorem t770_ok : checkTreeNode 12 85 5 [1,0,0,0,0,3,4,0,2,0,0] [] [] t770 = true := by
  decide +kernel
def t769 : CertTree := (.dual 10006 [(167,p 0x175cb524bae59cc2ce51e69a3082),(389,p 0x175cb524baa49cc24e51e69a3082),(833,p 0x175cb524a9e39cc1ce51a38e1882),(278,p 0xbae5a924cf1ce61238e1882)] [])
theorem t769_ok : checkTreeNode 12 85 5 [1,0,0,0,4,3,0,0,2,0,0] [] [] t769 = true := by
  decide +kernel
def t768 : CertTree := (.dual 10001 [(1111,p 0x175cb524ba649cc3c72905922082),(556,p 0x175cb52499e39cc34629048e1882),(555,p 0x17294a0a1082)] [])
theorem t768_ok : checkTreeNode 12 85 5 [1,0,0,4,0,3,0,0,2,0,0] [] [] t768 = true := by
  decide +kernel
def t767 : CertTree := (.dual 10003 [(385,p 0x175cb524bae59cc4cf1c831a3082),(384,p 0x175cb524ba641cc3cd1483122082),(962,p 0x175cb52499e39cc34910830e1882)] [])
theorem t767_ok : checkTreeNode 12 85 5 [1,0,4,0,0,3,0,0,2,0,0] [] [] t767 = true := by
  decide +kernel
def t766 : CertTree := (.advance 0 2 t2505)
theorem t766_ok : checkTreeNode 12 85 5 [1,4,0,0,0,3,0,0,2,0,0] [] [] t766 = true := by
  dsimp only [t766, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t2505_ok]
  decide +kernel
def t765 : CertTree := (.dual 48 [(2,p 0x2eb96a4975c939889e6962882),(1,p 0x2eb96a4974c839879a5922082),(2,p 0x2eb96a49744839879a4922082),(3,p 0x2eb96a49144739869638e1882),(1,p 0x5cb52888e738b10840a1082),(15,p 0x5ad6)] [])
theorem t765_ok : checkTreeNode 12 85 5 [1,0,0,0,0,3,0,0,2,0,0] [4] [] t765 = true := by
  decide +kernel
def t171 : CertTree := (.dual 48 [(2,p 0x5d75d75d320c51e68a310b),(1,p 0x5d75d74d11cc51a5883109),(2,p 0x5d75d74511cc51a4883109),(3,p 0x5d75d144f18c5163863107),(1,p 0x2e5a9444f18c6084205),(15,p 0x16b583)] [])
theorem t171_ok : checkTreeNode 12 85 4 [0,1,0,0,2,0,0,0,0,0,0] [3] [] t171 = true := by
  decide +kernel
def t169 : CertTree := (.dual 10004 [(146,p 0x2e5ad45d75d744829078e310d),(631,p 0x2e5ad45d75513c729058a3109),(485,p 0x2e5ad45d74513c62904883109),(49,p 0xb96b50a4a479e58a5205),(48,p 0xb96b50a4a479a58a5205),(49,p 0xb96b50a4a478c6305),(4369,p 0x16b583)] [])
theorem t169_ok : checkTreeNode 12 85 4 [0,1,0,2,0,0,0,0,0,3,0] [] [] t169 = true := by
  decide +kernel
def t168 : CertTree := (.dual 10000 [(222,p 0x2eb96a4975d344729068a310b),(111,p 0x2eb96a4974d13c72905883109),(889,p 0x2eb96a4974d13c62905883109),(111,p 0x2eb96a4954cf3c62905883109),(389,p 0x175cb52479e58a5205),(111,p 0x5ca52878c6305),(223,p 0x2d6b0c6305),(3000,p 0x16b583)] [])
theorem t168_ok : checkTreeNode 12 85 4 [0,1,0,2,0,0,0,0,3,0,0] [] [] t168 = true := by
  decide +kernel
def t167 : CertTree := (.dual 9999 [(333,p 0x2ebae5a505d344729068a310b),(667,p 0x2ebae5a504d13c62905883109),(333,p 0x2ebae5a504513c62904883109),(667,p 0x172d4a1e68a5285),(3000,p 0x16b583)] [])
theorem t167_ok : checkTreeNode 12 85 4 [0,1,0,2,0,0,0,3,0,0,0] [] [] t167 = true := by
  decide +kernel
def t166 : CertTree := (.dual 10002 [(213,p 0x2ebaeb9683933c729058a310b),(425,p 0x2ebaeb9683913c729058a310b),(213,p 0x2ebaeb9683913c729058a3109),(426,p 0x2ebae99283913c72904883109),(425,p 0x172d4a0e6305),(3404,p 0x16b583)] [])
theorem t166_ok : checkTreeNode 12 85 4 [0,1,0,2,0,0,3,0,0,0,0] [] [] t166 = true := by
  decide +kernel
def t165 : CertTree := (.dual 10000 [(306,p 0x2ebaebae59cc44829078c310d),(102,p 0x2ebaeba641cc3c729068a3109),(816,p 0x2ebaeba241cc3c62904883109),(103,p 0xbaeba278e730d18a4083185),(408,p 0x5d725290e7385),(153,p 0xb94a505),(51,p 0xb94a503),(3112,p 0x16b583)] [])
theorem t165_ok : checkTreeNode 12 85 4 [0,1,0,2,0,3,0,0,0,0,0] [] [] t165 = true := by
  decide +kernel
def t164 : CertTree := (.dual 10003 [(81,p 0x2ebaebae990628731068c310d),(651,p 0x2ebaebae990628731068a310b),(81,p 0x2ebaeba688e628731068a310b),(163,p 0x2ebaeba688e62863105883109),(81,p 0x2ebaea9e78e62863105883109),(163,p 0xbae5a523cd18c50c6205),(4552,p 0x16b583)] [])
theorem t164_ok : checkTreeNode 12 85 4 [0,1,0,2,3,0,0,0,0,0,0] [] [] t164 = true := by
  decide +kernel
def t163 : CertTree := (.dual 48 [(2,p 0x2ebaebae9a2394818a30a510b),(1,p 0x175d75d344f18a40a5189),(2,p 0xbaebae8a278c5209),(3,p 0xbaeba289e68a5207),(1,p 0x5cb52889e68a5285),(15,p 0x16b583)] [])
theorem t163_ok : checkTreeNode 12 85 4 [0,1,3,2,0,0,0,0,0,0,0] [] [] t163 = true := by
  decide +kernel
def t162 : CertTree := (.dual 8 [(1,p 0x2ebaebaa89e39482c518820c2),(1,p 0x5ca528318c),(3,p 0x5ad6)] [])
theorem t162_ok : checkTreeNode 12 85 4 [3,1,0,2,0,0,0,0,0,0,0] [] [] t162 = true := by
  decide +kernel
def t161 : CertTree := (.dual 48 [(2,p 0x5d75d75d344729068a310b),(1,p 0x5d75d74d13c62905883109),(2,p 0x5d75d74513c62904883109),(3,p 0x5d75d144f3452903863107),(1,p 0x5cb52889e68a5285),(15,p 0x16b583)] [])
theorem t161_ok : checkTreeNode 12 85 4 [0,1,0,2,0,0,0,0,0,0,0] [3] [] t161 = true := by
  decide +kernel
def t150 : CertTree := (.dual 48 [(2,p 0x2ebaeba689e6962882),(1,p 0x2ebae9a279a5922082),(2,p 0x2ebae8a279a4922082),(3,p 0x2eba289e69638e1882),(1,p 0x5a9444f34b10840a1082)] [])
theorem t150_ok : checkTreeNode 12 85 4 [1,0,0,0,0,0,0,0,0,0,2] [3] [] t150 = true := by
  decide +kernel
def t148 : CertTree := (.dual 10001 [(234,p 0x2e5ad42d692ebae79e6922082),(351,p 0x2e5ad42d692ea9e79a5922082),(351,p 0x2e5ad42d692e99e79a58e1882),(204,p 0x2e5ad42d692a99e79a48e1882),(410,p 0x2e5ad42d692a79e69648e1882),(29,p 0x2e5ad42d692a79e69648a1082),(117,p 0x2e5ad42d692679e69648a1082),(29,p 0x2e5ad42d692679e69638a1082),(1140,p 0xb96b50b5a479a59238a1082)] [])
theorem t148_ok : checkTreeNode 12 85 4 [1,0,0,0,0,0,0,0,3,2,0] [] [] t148 = true := by
  decide +kernel
def t140 : CertTree := (.dual 48 [(2,p 0x5cb5a8baeba689e6962882),(1,p 0x5cb5a8bae9a279a5922082),(2,p 0x5cb5a8bae8a279a4922082),(3,p 0x5cb5a8ba289e69638e1882),(1,p 0x2e5ad444f34b10840a1082),(15,p 0x5ad6)] [])
theorem t140_ok : checkTreeNode 12 85 4 [1,0,0,0,0,0,0,0,0,2,0] [3] [] t140 = true := by
  decide +kernel
def t138 : CertTree := (.dual 10001 [(234,p 0x2e5ad42d692ebae79e6922082),(351,p 0x2e5ad42d692ea9e79a5922082),(351,p 0x2e5ad42d692e99e79a58e1882),(204,p 0x2e5ad42d692a99e79a48e1882),(410,p 0x2e5ad42d692a79e69648e1882),(29,p 0x2e5ad42d692a79e69648a1082),(117,p 0x2e5ad42d692679e69648a1082),(29,p 0x2e5ad42d692679e69638a1082),(1140,p 0xb96b50b5a479a59238a1082)] [])
theorem t138_ok : checkTreeNode 12 85 4 [1,0,0,0,0,0,0,0,2,3,0] [] [] t138 = true := by
  decide +kernel
def t137 : CertTree := (.dual 10003 [(357,p 0x2eb96a48b520ba689a5922082),(1072,p 0x2eb96a48b5209a279a5922082),(357,p 0xb94a50d18a50a1082),(357,p 0x2e529414a50a1082)] [])
theorem t137_ok : checkTreeNode 12 85 4 [1,0,0,0,0,0,0,3,2,0,0] [] [] t137 = true := by
  decide +kernel
def t135 : CertTree := (.branch false t765 [(1,t766),(2,t767),(3,t768),(4,t769),(6,t770),(7,t771),(9,t772),(10,t773)])
theorem t135_ok : checkTreeNode 12 85 4 [1,0,0,0,0,3,0,0,2,0,0] [] [] t135 = true := by
  dsimp only [t135, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t765_ok,t766_ok,t767_ok,t768_ok,t769_ok,t770_ok,t771_ok,t772_ok,t773_ok]
  decide +kernel
end Pure12L85
