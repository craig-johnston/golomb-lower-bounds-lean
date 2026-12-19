import Pure12L85C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000

namespace Pure12L85
open LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge
open LeapsInBounds.Golomb
def t210328 : CertTree := (.conflictDup 0 3 7 9)
theorem t210328_ok : checkTreeNode 12 85 17 [1,5,12,8,14,7,3,16,2,9,4] [] [] t210328 = true := by
  decide +kernel
def t210327 : CertTree := (.dual 48 [(2,p 0xb968389418420a),(1,p 0x5c941c420c),(2,p 0x5c841c420c),(3,p 0x22420e),(1,p 0x4210)] [])
theorem t210327_ok : checkTreeNode 12 85 17 [1,5,12,8,14,7,3,0,2,9,4] [16] [] t210327 = true := by
  decide +kernel
def t208665 : CertTree := (.branch false t210327 [(7,t210328)])
theorem t208665_ok : checkTreeNode 12 85 16 [1,5,12,8,14,7,3,0,2,9,4] [] [] t208665 = true := by
  dsimp only [t208665, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t210327_ok,t210328_ok]
  decide +kernel
def t202993 : CertTree := (.conflictDup 4 7 7 10)
theorem t202993_ok : checkTreeNode 12 85 15 [1,5,0,10,8,12,3,14,2,7,4] [] [] t202993 = true := by
  decide +kernel
def t202992 : CertTree := (.conflictDup 0 3 4 6)
theorem t202992_ok : checkTreeNode 12 85 15 [1,5,14,10,8,12,3,0,2,7,4] [] [] t202992 = true := by
  decide +kernel
def t202991 : CertTree := (.dual 48 [(2,p 0xb968389418420a34518828c2),(1,p 0x5c941c420c2c418820c2),(2,p 0x5c841c420c24418820c2),(3,p 0x22420e1c318818c2),(1,p 0x4210)] [])
theorem t202991_ok : checkTreeNode 12 85 15 [1,5,0,10,8,12,3,0,2,7,4] [14] [] t202991 = true := by
  decide +kernel
def t202990 : CertTree := (.conflictDup 3 6 6 11)
theorem t202990_ok : checkTreeNode 12 85 15 [1,5,0,8,10,12,3,14,2,7,4] [] [] t202990 = true := by
  decide +kernel
def t202989 : CertTree := (.conflictDup 2 4 4 6)
theorem t202989_ok : checkTreeNode 12 85 15 [1,5,14,8,10,12,3,0,2,7,4] [] [] t202989 = true := by
  decide +kernel
def t202988 : CertTree := (.dual 48 [(2,p 0xb968389418420a34518828c2),(1,p 0x5c941c420c2c418820c2),(2,p 0x5c841c420c24418820c2),(3,p 0x22420e1c318818c2),(1,p 0x4210)] [])
theorem t202988_ok : checkTreeNode 12 85 15 [1,5,0,8,10,12,3,0,2,7,4] [14] [] t202988 = true := by
  decide +kernel
def t202987 : CertTree := (.conflictDup 4 6 6 9)
theorem t202987_ok : checkTreeNode 12 85 15 [1,5,0,8,12,7,3,14,2,9,4] [] [] t202987 = true := by
  decide +kernel
def t202986 : CertTree := (.conflictDup 2 4 4 7)
theorem t202986_ok : checkTreeNode 12 85 15 [1,5,14,8,12,7,3,0,2,9,4] [] [] t202986 = true := by
  decide +kernel
def t202985 : CertTree := (.dual 48 [(2,p 0xb968389418420a34518828c2),(1,p 0x5c941c420c2c418820c2),(2,p 0x5c841c420c24418820c2),(3,p 0x22420e1c318818c2),(1,p 0x4210)] [])
theorem t202985_ok : checkTreeNode 12 85 15 [1,5,0,8,12,7,3,0,2,9,4] [14] [] t202985 = true := by
  decide +kernel
def t202984 : CertTree := (.conflictDup 1 4 7 10)
theorem t202984_ok : checkTreeNode 12 85 15 [1,5,12,8,0,7,3,14,2,9,4] [] [] t202984 = true := by
  decide +kernel
def t202983 : CertTree := (.advance 8 11 t208665)
theorem t202983_ok : checkTreeNode 12 85 15 [1,5,12,8,14,7,3,0,2,9,4] [] [] t202983 = true := by
  dsimp only [t202983, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t208665_ok]
  decide +kernel
def t202982 : CertTree := (.dual 48 [(2,p 0x172d071283111ca40c51852882942),(1,p 0x5c941c420c3c62902946),(2,p 0x2e420e21061e3148),(3,p 0x1121071a2948),(1,p 0x8420294a)] [])
theorem t202982_ok : checkTreeNode 12 85 15 [1,5,12,8,0,7,3,0,2,9,4] [14] [] t202982 = true := by
  decide +kernel
def t189982 : CertTree := (.branch false t202991 [(2,t202992),(7,t202993)])
theorem t189982_ok : checkTreeNode 12 85 14 [1,5,0,10,8,12,3,0,2,7,4] [] [] t189982 = true := by
  dsimp only [t189982, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t202991_ok,t202992_ok,t202993_ok]
  decide +kernel
def t189981 : CertTree := (.branch false t202988 [(2,t202989),(7,t202990)])
theorem t189981_ok : checkTreeNode 12 85 14 [1,5,0,8,10,12,3,0,2,7,4] [] [] t189981 = true := by
  dsimp only [t189981, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t202988_ok,t202989_ok,t202990_ok]
  decide +kernel
def t189980 : CertTree := (.branch false t202985 [(2,t202986),(7,t202987)])
theorem t189980_ok : checkTreeNode 12 85 14 [1,5,0,8,12,7,3,0,2,9,4] [] [] t189980 = true := by
  dsimp only [t189980, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t202985_ok,t202986_ok,t202987_ok]
  decide +kernel
def t189979 : CertTree := (.branch false t202982 [(4,t202983),(7,t202984)])
theorem t189979_ok : checkTreeNode 12 85 14 [1,5,12,8,0,7,3,0,2,9,4] [] [] t189979 = true := by
  dsimp only [t189979, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t202982_ok,t202983_ok,t202984_ok]
  decide +kernel
def t163973 : CertTree := (.dual 48 [(2,p 0x4c8314398834518828c2),(1,p 0x44731431882c418820c2),(2,p 0x447314318824418820c2),(3,p 0x1e318a1c318818c2),(1,p 0x318c)] [])
theorem t163973_ok : checkTreeNode 12 85 13 [1,5,0,10,8,0,3,12,2,7,4] [] [] t163973 = true := by
  decide +kernel
def t163972 : CertTree := (.advance 8 11 t189982)
theorem t163972_ok : checkTreeNode 12 85 13 [1,5,0,10,8,12,3,0,2,7,4] [] [] t163972 = true := by
  dsimp only [t163972, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t189982_ok]
  decide +kernel
def t163971 : CertTree := (.conflictDup 0 3 3 5)
theorem t163971_ok : checkTreeNode 12 85 13 [1,5,12,10,8,0,3,0,2,7,4] [] [] t163971 = true := by
  decide +kernel
def t163970 : CertTree := (.dual 48 [(2,p 0x2e5a0e4c8314398834518828c2),(1,p 0x2e4a0e44731431882c418820c2),(2,p 0x2e420e447314318824418820c2),(3,p 0x1121071e318a1c318818c2),(1,p 0x8420318c)] [])
theorem t163970_ok : checkTreeNode 12 85 13 [1,5,0,10,8,0,3,0,2,7,4] [12] [] t163970 = true := by
  decide +kernel
def t163969 : CertTree := (.dual 48 [(2,p 0x4c8314398834518828c2),(1,p 0x44731431882c418820c2),(2,p 0x447314318824418820c2),(3,p 0x1e318a1c318818c2),(1,p 0x318c)] [])
theorem t163969_ok : checkTreeNode 12 85 13 [1,5,0,8,10,0,3,12,2,7,4] [] [] t163969 = true := by
  decide +kernel
def t163968 : CertTree := (.advance 8 11 t189981)
theorem t163968_ok : checkTreeNode 12 85 13 [1,5,0,8,10,12,3,0,2,7,4] [] [] t163968 = true := by
  dsimp only [t163968, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t189981_ok]
  decide +kernel
def t163967 : CertTree := (.conflictDup 0 3 3 5)
theorem t163967_ok : checkTreeNode 12 85 13 [1,5,12,8,10,0,3,0,2,7,4] [] [] t163967 = true := by
  decide +kernel
def t163966 : CertTree := (.dual 48 [(2,p 0x2e5a0e4c8314398834518828c2),(1,p 0x2e4a0e44731431882c418820c2),(2,p 0x2e420e447314318824418820c2),(3,p 0x1121071e318a1c318818c2),(1,p 0x8420318c)] [])
theorem t163966_ok : checkTreeNode 12 85 13 [1,5,0,8,10,0,3,0,2,7,4] [12] [] t163966 = true := by
  decide +kernel
def t163965 : CertTree := (.conflictDup 6 8 8 11)
theorem t163965_ok : checkTreeNode 12 85 13 [1,5,0,8,0,7,3,12,2,9,4] [] [] t163965 = true := by
  decide +kernel
def t163964 : CertTree := (.advance 9 11 t189980)
theorem t163964_ok : checkTreeNode 12 85 13 [1,5,0,8,12,7,3,0,2,9,4] [] [] t163964 = true := by
  dsimp only [t163964, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t189980_ok]
  decide +kernel
def t163963 : CertTree := (.advance 9 11 t189979)
theorem t163963_ok : checkTreeNode 12 85 13 [1,5,12,8,0,7,3,0,2,9,4] [] [] t163963 = true := by
  dsimp only [t163963, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t189979_ok]
  decide +kernel
def t163962 : CertTree := (.dual 48 [(2,p 0x2e5a0e250622394834518828c2),(1,p 0x2e4a0e21061e31482c418820c2),(2,p 0x2e420e21061e314824418820c2),(3,p 0x1121071a29481c318818c2),(1,p 0x8420294a)] [])
theorem t163962_ok : checkTreeNode 12 85 13 [1,5,0,8,0,7,3,0,2,9,4] [12] [] t163962 = true := by
  decide +kernel
def t126524 : CertTree := (.branch false t163970 [(2,t163971),(5,t163972),(7,t163973)])
theorem t126524_ok : checkTreeNode 12 85 12 [1,5,0,10,8,0,3,0,2,7,4] [] [] t126524 = true := by
  dsimp only [t126524, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t163970_ok,t163971_ok,t163972_ok,t163973_ok]
  decide +kernel
def t126523 : CertTree := (.branch false t163966 [(2,t163967),(5,t163968),(7,t163969)])
theorem t126523_ok : checkTreeNode 12 85 12 [1,5,0,8,10,0,3,0,2,7,4] [] [] t126523 = true := by
  dsimp only [t126523, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t163966_ok,t163967_ok,t163968_ok,t163969_ok]
  decide +kernel
def t126522 : CertTree := (.branch false t163962 [(2,t163963),(4,t163964),(7,t163965)])
theorem t126522_ok : checkTreeNode 12 85 12 [1,5,0,8,0,7,3,0,2,9,4] [] [] t126522 = true := by
  dsimp only [t126522, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t163962_ok,t163963_ok,t163964_ok,t163965_ok]
  decide +kernel
def t126521 : CertTree := (.conflictDup 6 8 8 11)
theorem t126521_ok : checkTreeNode 12 85 12 [1,5,0,9,7,0,3,11,2,8,4] [] [] t126521 = true := by
  decide +kernel
def t126520 : CertTree := (.conflictDup 5 7 8 11)
theorem t126520_ok : checkTreeNode 12 85 12 [1,5,0,9,7,11,3,0,2,8,4] [] [] t126520 = true := by
  decide +kernel
def t126519 : CertTree := (.conflictDup 1 3 3 5)
theorem t126519_ok : checkTreeNode 12 85 12 [1,5,11,9,7,0,3,0,2,8,4] [] [] t126519 = true := by
  decide +kernel
def t126518 : CertTree := (.dual 48 [(2,p 0x2e5a0e4c8314398834518828c2),(1,p 0x2e4a0e44731431882c418820c2),(2,p 0x2e420e447314318824418820c2),(3,p 0x1121071e318a1c318818c2),(1,p 0x8420318c)] [])
theorem t126518_ok : checkTreeNode 12 85 12 [1,5,0,9,7,0,3,0,2,8,4] [11] [] t126518 = true := by
  decide +kernel
def t126517 : CertTree := (.conflictDup 6 8 8 11)
theorem t126517_ok : checkTreeNode 12 85 12 [1,5,0,7,9,0,3,11,2,8,4] [] [] t126517 = true := by
  decide +kernel
def t126516 : CertTree := (.conflictDup 5 7 8 11)
theorem t126516_ok : checkTreeNode 12 85 12 [1,5,0,7,9,11,3,0,2,8,4] [] [] t126516 = true := by
  decide +kernel
def t126515 : CertTree := (.conflictDup 1 3 3 5)
theorem t126515_ok : checkTreeNode 12 85 12 [1,5,11,7,9,0,3,0,2,8,4] [] [] t126515 = true := by
  decide +kernel
def t126514 : CertTree := (.dual 48 [(2,p 0x2e5a0e4c8314398834518828c2),(1,p 0x2e4a0e44731431882c418820c2),(2,p 0x2e420e447314318824418820c2),(3,p 0x1121071e318a1c318818c2),(1,p 0x8420318c)] [])
theorem t126514_ok : checkTreeNode 12 85 12 [1,5,0,7,9,0,3,0,2,8,4] [11] [] t126514 = true := by
  decide +kernel
def t89508 : CertTree := (.conflictDup 6 8 8 11)
theorem t89508_ok : checkTreeNode 12 85 11 [1,5,0,0,8,0,3,10,2,7,4] [] [] t89508 = true := by
  decide +kernel
def t89507 : CertTree := (.conflictDup 5 7 8 11)
theorem t89507_ok : checkTreeNode 12 85 11 [1,5,0,0,8,10,3,0,2,7,4] [] [] t89507 = true := by
  decide +kernel
def t89506 : CertTree := (.advance 9 11 t126524)
theorem t89506_ok : checkTreeNode 12 85 11 [1,5,0,10,8,0,3,0,2,7,4] [] [] t89506 = true := by
  dsimp only [t89506, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t126524_ok]
  decide +kernel
def t89505 : CertTree := (.dual 10001 [(1429,p 0x2a4a0e3c731458841842082102),(714,p 0x992838f1cc5162106),(714,p 0x73182108)] [])
theorem t89505_ok : checkTreeNode 12 85 11 [1,5,10,0,8,0,3,0,2,7,4] [] [] t89505 = true := by
  decide +kernel
def t89504 : CertTree := (.dual 48 [(2,p 0x5cb41c990628f34518828c2),(1,p 0x5c941c88e628d2c418820c2),(2,p 0x5c841c88e628d24418820c2),(3,p 0x44841c78c628b1c318818c2),(1,p 0x1084063182108)] [])
theorem t89504_ok : checkTreeNode 12 85 11 [1,5,0,0,8,0,3,0,2,7,4] [10] [] t89504 = true := by
  decide +kernel
def t89503 : CertTree := (.conflictDup 6 8 8 11)
theorem t89503_ok : checkTreeNode 12 85 11 [1,5,0,8,0,0,3,10,2,7,4] [] [] t89503 = true := by
  decide +kernel
def t89502 : CertTree := (.conflictDup 5 7 8 11)
theorem t89502_ok : checkTreeNode 12 85 11 [1,5,0,8,0,10,3,0,2,7,4] [] [] t89502 = true := by
  decide +kernel
def t89501 : CertTree := (.advance 9 11 t126523)
theorem t89501_ok : checkTreeNode 12 85 11 [1,5,0,8,10,0,3,0,2,7,4] [] [] t89501 = true := by
  dsimp only [t89501, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t126523_ok]
  decide +kernel
def t89500 : CertTree := (.dual 8 [(1,p 0x4c941c79a2948),(1,p 0x44841c79a2948),(1,p 0x44841c7962948)] [])
theorem t89500_ok : checkTreeNode 12 85 11 [1,5,10,8,0,0,3,0,2,7,4] [] [] t89500 = true := by
  decide +kernel
def t89499 : CertTree := (.dual 48 [(2,p 0x5cb41c9a2394834518828c2),(1,p 0x5c941c89e31482c418820c2),(2,p 0x5c841c89e314824418820c2),(3,p 0x44841c79a29481c318818c2),(1,p 0x21081a294a)] [])
theorem t89499_ok : checkTreeNode 12 85 11 [1,5,0,8,0,0,3,0,2,7,4] [10] [] t89499 = true := by
  decide +kernel
def t89498 : CertTree := (.advance 8 10 t126522)
theorem t89498_ok : checkTreeNode 12 85 11 [1,5,0,8,0,7,3,0,2,9,4] [] [] t89498 = true := by
  dsimp only [t89498, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t126522_ok]
  decide +kernel
def t89497 : CertTree := (.branch false t126518 [(2,t126519),(5,t126520),(7,t126521)])
theorem t89497_ok : checkTreeNode 12 85 11 [1,5,0,9,7,0,3,0,2,8,4] [] [] t89497 = true := by
  dsimp only [t89497, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t126518_ok,t126519_ok,t126520_ok,t126521_ok]
  decide +kernel
def t89496 : CertTree := (.conflictDup 3 5 8 11)
theorem t89496_ok : checkTreeNode 12 85 11 [1,5,0,9,7,8,3,0,2,10,4] [] [] t89496 = true := by
  decide +kernel
def t89495 : CertTree := (.conflictDup 4 6 6 9)
theorem t89495_ok : checkTreeNode 12 85 11 [1,5,0,9,7,8,3,10,2,0,4] [] [] t89495 = true := by
  decide +kernel
def t89494 : CertTree := (.conflictDup 1 3 4 6)
theorem t89494_ok : checkTreeNode 12 85 11 [1,5,10,9,7,8,3,0,2,0,4] [] [] t89494 = true := by
  decide +kernel
def t89493 : CertTree := (.dual 48 [(2,p 0x5cb524b968389418420a34518828c2),(1,p 0x2e5a925c941c420c2c418820c2),(2,p 0x2e5a925c841c420c24418820c2),(3,p 0x172d4922420e1c318818c2),(1,p 0xb5284210)] [])
theorem t89493_ok : checkTreeNode 12 85 11 [1,5,0,9,7,8,3,0,2,0,4] [10] [] t89493 = true := by
  decide +kernel
def t89492 : CertTree := (.conflictDup 4 6 8 11)
theorem t89492_ok : checkTreeNode 12 85 11 [1,5,0,8,7,9,3,0,2,10,4] [] [] t89492 = true := by
  decide +kernel
def t89491 : CertTree := (.conflictDup 5 7 7 9)
theorem t89491_ok : checkTreeNode 12 85 11 [1,5,0,8,7,9,3,10,2,0,4] [] [] t89491 = true := by
  decide +kernel
def t89490 : CertTree := (.conflictDup 0 3 4 6)
theorem t89490_ok : checkTreeNode 12 85 11 [1,5,10,8,7,9,3,0,2,0,4] [] [] t89490 = true := by
  decide +kernel
def t89489 : CertTree := (.dual 48 [(2,p 0x5cb524b968389418420a34518828c2),(1,p 0x2e5a925c941c420c2c418820c2),(2,p 0x2e5a925c841c420c24418820c2),(3,p 0x172d4922420e1c318818c2),(1,p 0xb5284210)] [])
theorem t89489_ok : checkTreeNode 12 85 11 [1,5,0,8,7,9,3,0,2,0,4] [10] [] t89489 = true := by
  decide +kernel
def t89488 : CertTree := (.branch false t126514 [(2,t126515),(5,t126516),(7,t126517)])
theorem t89488_ok : checkTreeNode 12 85 11 [1,5,0,7,9,0,3,0,2,8,4] [] [] t89488 = true := by
  dsimp only [t89488, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t126514_ok,t126515_ok,t126516_ok,t126517_ok]
  decide +kernel
def t89487 : CertTree := (.conflictDup 3 5 8 11)
theorem t89487_ok : checkTreeNode 12 85 11 [1,5,0,7,9,8,3,0,2,10,4] [] [] t89487 = true := by
  decide +kernel
def t89486 : CertTree := (.dual 48 [(2,p 0xb96a48b5205a8e34518828c2),(1,p 0x5cb5245a902c418820c2),(2,p 0x5cb5245a9024418820c2),(3,p 0x2e5a921c318818c2),(1,p 0x5a94)] [])
theorem t89486_ok : checkTreeNode 12 85 11 [1,5,0,7,9,8,3,10,2,0,4] [] [] t89486 = true := by
  decide +kernel
def t89485 : CertTree := (.conflictDup 2 4 4 6)
theorem t89485_ok : checkTreeNode 12 85 11 [1,5,10,7,9,8,3,0,2,0,4] [] [] t89485 = true := by
  decide +kernel
def t89484 : CertTree := (.dual 48 [(2,p 0x5cb524b968389418420a34518828c2),(1,p 0x2e5a925c941c420c2c418820c2),(2,p 0x2e5a925c841c420c24418820c2),(3,p 0x172d4922420e1c318818c2),(1,p 0xb5284210)] [])
theorem t89484_ok : checkTreeNode 12 85 11 [1,5,0,7,9,8,3,0,2,0,4] [10] [] t89484 = true := by
  decide +kernel
def t89483 : CertTree := (.conflictDup 5 7 8 10)
theorem t89483_ok : checkTreeNode 12 85 11 [1,5,0,7,8,9,3,0,2,10,4] [] [] t89483 = true := by
  decide +kernel
def t89482 : CertTree := (.conflictDup 5 7 7 9)
theorem t89482_ok : checkTreeNode 12 85 11 [1,5,0,7,8,9,3,10,2,0,4] [] [] t89482 = true := by
  decide +kernel
def t89481 : CertTree := (.conflictDup 2 4 4 6)
theorem t89481_ok : checkTreeNode 12 85 11 [1,5,10,7,8,9,3,0,2,0,4] [] [] t89481 = true := by
  decide +kernel
def t89480 : CertTree := (.dual 48 [(2,p 0x5cb524b968389418420a34518828c2),(1,p 0x2e5a925c941c420c2c418820c2),(2,p 0x2e5a925c841c420c24418820c2),(3,p 0x172d4922420e1c318818c2),(1,p 0xb5284210)] [])
theorem t89480_ok : checkTreeNode 12 85 11 [1,5,0,7,8,9,3,0,2,0,4] [10] [] t89480 = true := by
  decide +kernel
def t53604 : CertTree := (.dual 9998 [(769,p 0x5ca41c4a0c3cf24418820c2),(769,p 0x264a0e3cb24318818c2),(2308,p 0x59218c6)] [])
theorem t53604_ok : checkTreeNode 12 85 10 [1,6,0,0,0,5,3,0,2,9,4] [] [] t53604 = true := by
  decide +kernel
def t53603 : CertTree := (.dual 48 [(2,p 0xb96a48b5205a8e44f34518828c2),(1,p 0x5cb5245a903cd2c418820c2),(2,p 0x5cb5245a903cd24418820c2),(3,p 0x2e5a9234b1c318818c2),(1,p 0x2d4a162108)] [])
theorem t53603_ok : checkTreeNode 12 85 10 [1,6,0,0,0,5,3,9,2,0,4] [] [] t53603 = true := by
  decide +kernel
def t53602 : CertTree := (.dual 9996 [(169,p 0x172d492e5a0e2d061682933c718838c2),(112,p 0x172d492e5a0e2d061482933c718838c2),(168,p 0x172d492e5a0e2d061482913c618830c2),(1180,p 0x5cb524890838b1c318818c2),(56,p 0x1729491218c6)] [])
theorem t53602_ok : checkTreeNode 12 85 10 [1,6,0,0,9,5,3,0,2,0,4] [] [] t53602 = true := by
  decide +kernel
def t53601 : CertTree := (.dual 6 [(1,p 0x172d49264a0e25061e394824418820c2)] [])
theorem t53601_ok : checkTreeNode 12 85 10 [1,6,0,9,0,5,3,0,2,0,4] [] [] t53601 = true := by
  decide +kernel
def t53600 : CertTree := (.dual 16 [(2,p 0x172d49264a0e25061e68841842082102),(1,p 0x2e5a924c941c7962106),(1,p 0x172d491a2108)] [])
theorem t53600_ok : checkTreeNode 12 85 10 [1,6,9,0,0,5,3,0,2,0,4] [] [] t53600 = true := by
  decide +kernel
def t53599 : CertTree := (.dual 48 [(2,p 0x2e5a925cb41c4a0c44f34518828c2),(1,p 0x2e5a925c941c420c3cd2c418820c2),(2,p 0x2e5a925c841c420c3cd24418820c2),(3,p 0x172d4922420e34b1c318818c2),(1,p 0x5a942108162108)] [])
theorem t53599_ok : checkTreeNode 12 85 10 [1,6,0,0,0,5,3,0,2,0,4] [9] [] t53599 = true := by
  decide +kernel
def t53598 : CertTree := (.conflictDup 6 8 9 11)
theorem t53598_ok : checkTreeNode 12 85 10 [1,6,0,0,5,0,3,9,2,8,4] [] [] t53598 = true := by
  decide +kernel
def t53597 : CertTree := (.conflictDup 5 7 9 11)
theorem t53597_ok : checkTreeNode 12 85 10 [1,6,0,0,5,9,3,0,2,8,4] [] [] t53597 = true := by
  decide +kernel
def t53596 : CertTree := (.conflictDup 3 5 8 11)
theorem t53596_ok : checkTreeNode 12 85 10 [1,6,0,9,5,0,3,0,2,8,4] [] [] t53596 = true := by
  decide +kernel
def t53595 : CertTree := (.dual 10000 [(833,p 0x264a0e3c731458a41842082102),(1667,p 0x992838f1cc5162106)] [])
theorem t53595_ok : checkTreeNode 12 85 10 [1,6,9,0,5,0,3,0,2,8,4] [] [] t53595 = true := by
  decide +kernel
def t53594 : CertTree := (.dual 48 [(2,p 0x5cb41c990628f34518828c2),(1,p 0x5c941c88e628d2c418820c2),(2,p 0x5c841c88e628d24418820c2),(3,p 0x44841c78c628b1c318818c2),(1,p 0x1084063182108)] [])
theorem t53594_ok : checkTreeNode 12 85 10 [1,6,0,0,5,0,3,0,2,8,4] [9] [] t53594 = true := by
  decide +kernel
def t53593 : CertTree := (.conflictDup 3 5 9 11)
theorem t53593_ok : checkTreeNode 12 85 10 [1,6,0,8,5,0,3,0,2,9,4] [] [] t53593 = true := by
  decide +kernel
def t53592 : CertTree := (.dual 48 [(2,p 0xb96a48b5205a8e4c8314398834518828c2),(1,p 0x5cb5245a9044731431882c418820c2),(2,p 0x5cb5245a90447314318824418820c2),(3,p 0x172d491e318a1c318818c2),(1,p 0xb528318c)] [])
theorem t53592_ok : checkTreeNode 12 85 10 [1,6,0,8,5,0,3,9,2,0,4] [] [] t53592 = true := by
  decide +kernel
def t53591 : CertTree := (.dual 10005 [(667,p 0xb96a4972d0716830941442083c718838c2),(3333,p 0x5294)] [])
theorem t53591_ok : checkTreeNode 12 85 10 [1,6,0,8,5,9,3,0,2,0,4] [] [] t53591 = true := by
  decide +kernel
def t53590 : CertTree := (.dual 10002 [(217,p 0x172d492e4a0e4473143988),(870,p 0x172d492e4a0e4473143188),(217,p 0x172d49264a0e4473143188),(653,p 0xb96a49121071e318a)] [])
theorem t53590_ok : checkTreeNode 12 85 10 [1,6,9,8,5,0,3,0,2,0,4] [] [] t53590 = true := by
  decide +kernel
def t53589 : CertTree := (.dual 48 [(2,p 0x172d492e5a0e4c8314398834518828c2),(1,p 0x172d492e4a0e44731431882c418820c2),(2,p 0x172d492e420e447314318824418820c2),(3,p 0xb96a49121071e318a1c318818c2),(1,p 0x16a508420318c)] [])
theorem t53589_ok : checkTreeNode 12 85 10 [1,6,0,8,5,0,3,0,2,0,4] [9] [] t53589 = true := by
  decide +kernel
def t53588 : CertTree := (.conflictDup 6 8 9 11)
theorem t53588_ok : checkTreeNode 12 85 10 [1,6,0,5,0,0,3,9,2,8,4] [] [] t53588 = true := by
  decide +kernel
def t53587 : CertTree := (.conflictDup 5 7 9 11)
theorem t53587_ok : checkTreeNode 12 85 10 [1,6,0,5,0,9,3,0,2,8,4] [] [] t53587 = true := by
  decide +kernel
def t53586 : CertTree := (.conflictDup 3 5 8 11)
theorem t53586_ok : checkTreeNode 12 85 10 [1,6,0,5,9,0,3,0,2,8,4] [] [] t53586 = true := by
  decide +kernel
def t53585 : CertTree := (.conflictDup 2 4 8 11)
theorem t53585_ok : checkTreeNode 12 85 10 [1,6,9,5,0,0,3,0,2,8,4] [] [] t53585 = true := by
  decide +kernel
def t53584 : CertTree := (.dual 48 [(2,p 0x5cb41c9a2394834518828c2),(1,p 0x5c941c89e31482c418820c2),(2,p 0x5c841c89e314824418820c2),(3,p 0x44841c79a29481c318818c2),(1,p 0x21081a294a)] [])
theorem t53584_ok : checkTreeNode 12 85 10 [1,6,0,5,0,0,3,0,2,8,4] [9] [] t53584 = true := by
  decide +kernel
def t53583 : CertTree := (.conflictDup 5 7 8 10)
theorem t53583_ok : checkTreeNode 12 85 10 [1,6,0,5,0,8,3,0,2,9,4] [] [] t53583 = true := by
  decide +kernel
def t53582 : CertTree := (.conflictDup 5 7 7 9)
theorem t53582_ok : checkTreeNode 12 85 10 [1,6,0,5,0,8,3,9,2,0,4] [] [] t53582 = true := by
  decide +kernel
def t53581 : CertTree := (.dual 10005 [(667,p 0xb96a4972d0716830941442083c718838c2),(3333,p 0x5294)] [])
theorem t53581_ok : checkTreeNode 12 85 10 [1,6,0,5,9,8,3,0,2,0,4] [] [] t53581 = true := by
  decide +kernel
def t53580 : CertTree := (.dual 9998 [(227,p 0xb96a4972d0716831320a40e51872883942),(1137,p 0x172d49264a0e21061e2948),(454,p 0xb96a49121071a2948)] [])
theorem t53580_ok : checkTreeNode 12 85 10 [1,6,9,5,0,8,3,0,2,0,4] [] [] t53580 = true := by
  decide +kernel
def t53579 : CertTree := (.dual 48 [(2,p 0x172d492e5a0e250622394834518828c2),(1,p 0x172d492e4a0e21061e31482c418820c2),(2,p 0x172d492e420e21061e314824418820c2),(3,p 0xb96a49121071a29481c318818c2),(1,p 0x16a508420294a)] [])
theorem t53579_ok : checkTreeNode 12 85 10 [1,6,0,5,0,8,3,0,2,0,4] [9] [] t53579 = true := by
  decide +kernel
def t53578 : CertTree := (.branch false t89504 [(2,t89505),(3,t89506),(5,t89507),(7,t89508)])
theorem t53578_ok : checkTreeNode 12 85 10 [1,5,0,0,8,0,3,0,2,7,4] [] [] t53578 = true := by
  dsimp only [t53578, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t89504_ok,t89505_ok,t89506_ok,t89507_ok,t89508_ok]
  decide +kernel
def t53577 : CertTree := (.branch false t89499 [(2,t89500),(4,t89501),(5,t89502),(7,t89503)])
theorem t53577_ok : checkTreeNode 12 85 10 [1,5,0,8,0,0,3,0,2,7,4] [] [] t53577 = true := by
  dsimp only [t53577, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t89499_ok,t89500_ok,t89501_ok,t89502_ok,t89503_ok]
  decide +kernel
def t53576 : CertTree := (.conflictDup 4 6 8 11)
theorem t53576_ok : checkTreeNode 12 85 10 [1,5,0,0,8,7,3,0,2,9,4] [] [] t53576 = true := by
  decide +kernel
def t53575 : CertTree := (.dual 48 [(2,p 0x2e5a922d4816a38f34518828c2),(1,p 0x172d4916a40d2c418820c2),(2,p 0x172d4916a40d24418820c2),(3,p 0xb96a48b1c318818c2),(1,p 0xb5282108)] [])
theorem t53575_ok : checkTreeNode 12 85 10 [1,5,0,0,8,7,3,9,2,0,4] [] [] t53575 = true := by
  decide +kernel
def t53574 : CertTree := (.dual 10005 [(667,p 0xb96a4972d0716830941442083c718838c2),(3333,p 0x5294)] [])
theorem t53574_ok : checkTreeNode 12 85 10 [1,5,0,9,8,7,3,0,2,0,4] [] [] t53574 = true := by
  decide +kernel
def t53573 : CertTree := (.conflictDup 0 3 4 6)
theorem t53573_ok : checkTreeNode 12 85 10 [1,5,9,0,8,7,3,0,2,0,4] [] [] t53573 = true := by
  decide +kernel
def t53572 : CertTree := (.dual 48 [(2,p 0x172d492e5a0e250610828f34518828c2),(1,p 0xb96a497250710830d2c418820c2),(2,p 0xb96a497210710830d24418820c2),(3,p 0x5cb524890838b1c318818c2),(1,p 0x16a5084202108)] [])
theorem t53572_ok : checkTreeNode 12 85 10 [1,5,0,0,8,7,3,0,2,0,4] [9] [] t53572 = true := by
  decide +kernel
def t53571 : CertTree := (.advance 5 7 t89498)
theorem t53571_ok : checkTreeNode 12 85 10 [1,5,0,8,0,7,3,0,2,9,4] [] [] t53571 = true := by
  dsimp only [t53571, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t89498_ok]
  decide +kernel
def t53570 : CertTree := (.dual 48 [(2,p 0x5cb5245a902d4722394834518828c2),(1,p 0x2e5a922d481e31482c418820c2),(2,p 0x2e5a922d481e314824418820c2),(3,p 0x172d491a29481c318818c2),(1,p 0xb528294a)] [])
theorem t53570_ok : checkTreeNode 12 85 10 [1,5,0,8,0,7,3,9,2,0,4] [] [] t53570 = true := by
  decide +kernel
def t53569 : CertTree := (.dual 10005 [(667,p 0xb96a4972d0716830941442083c718838c2),(3333,p 0x5294)] [])
theorem t53569_ok : checkTreeNode 12 85 10 [1,5,0,8,9,7,3,0,2,0,4] [] [] t53569 = true := by
  decide +kernel
def t53568 : CertTree := (.dual 4 [(1,p 0xb96a49325071e2948)] [])
theorem t53568_ok : checkTreeNode 12 85 10 [1,5,9,8,0,7,3,0,2,0,4] [] [] t53568 = true := by
  decide +kernel
def t53567 : CertTree := (.dual 48 [(2,p 0x172d492e5a0e250622394834518828c2),(1,p 0x172d492e4a0e21061e31482c418820c2),(2,p 0x172d492e420e21061e314824418820c2),(3,p 0xb96a49121071a29481c318818c2),(1,p 0x16a508420294a)] [])
theorem t53567_ok : checkTreeNode 12 85 10 [1,5,0,8,0,7,3,0,2,0,4] [9] [] t53567 = true := by
  decide +kernel
def t53566 : CertTree := (.conflictDup 6 8 9 11)
theorem t53566_ok : checkTreeNode 12 85 10 [1,5,0,0,7,0,3,9,2,8,4] [] [] t53566 = true := by
  decide +kernel
def t53565 : CertTree := (.conflictDup 5 7 9 11)
theorem t53565_ok : checkTreeNode 12 85 10 [1,5,0,0,7,9,3,0,2,8,4] [] [] t53565 = true := by
  decide +kernel
def t53564 : CertTree := (.advance 8 10 t89497)
theorem t53564_ok : checkTreeNode 12 85 10 [1,5,0,9,7,0,3,0,2,8,4] [] [] t53564 = true := by
  dsimp only [t53564, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t89497_ok]
  decide +kernel
def t53563 : CertTree := (.conflictDup 1 3 8 11)
theorem t53563_ok : checkTreeNode 12 85 10 [1,5,9,0,7,0,3,0,2,8,4] [] [] t53563 = true := by
  decide +kernel
def t53562 : CertTree := (.dual 48 [(2,p 0x5cb41c990628f34518828c2),(1,p 0x5c941c88e628d2c418820c2),(2,p 0x5c841c88e628d24418820c2),(3,p 0x44841c78c628b1c318818c2),(1,p 0x1084063182108)] [])
theorem t53562_ok : checkTreeNode 12 85 10 [1,5,0,0,7,0,3,0,2,8,4] [9] [] t53562 = true := by
  decide +kernel
def t53561 : CertTree := (.conflictDup 4 6 8 11)
theorem t53561_ok : checkTreeNode 12 85 10 [1,5,0,0,7,8,3,0,2,9,4] [] [] t53561 = true := by
  decide +kernel
def t53560 : CertTree := (.conflictDup 5 7 7 9)
theorem t53560_ok : checkTreeNode 12 85 10 [1,5,0,0,7,8,3,9,2,0,4] [] [] t53560 = true := by
  decide +kernel
def t53559 : CertTree := (.branch false t89493 [(2,t89494),(7,t89495),(9,t89496)])
theorem t53559_ok : checkTreeNode 12 85 10 [1,5,0,9,7,8,3,0,2,0,4] [] [] t53559 = true := by
  dsimp only [t53559, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t89493_ok,t89494_ok,t89495_ok,t89496_ok]
  decide +kernel
def t53558 : CertTree := (.conflictDup 0 3 4 6)
theorem t53558_ok : checkTreeNode 12 85 10 [1,5,9,0,7,8,3,0,2,0,4] [] [] t53558 = true := by
  decide +kernel
def t53557 : CertTree := (.dual 48 [(2,p 0x172d492e5a0e250610828f34518828c2),(1,p 0xb96a497250710830d2c418820c2),(2,p 0xb96a497210710830d24418820c2),(3,p 0x5cb524890838b1c318818c2),(1,p 0x16a5084202108)] [])
theorem t53557_ok : checkTreeNode 12 85 10 [1,5,0,0,7,8,3,0,2,0,4] [9] [] t53557 = true := by
  decide +kernel
def t53556 : CertTree := (.conflictDup 3 5 8 11)
theorem t53556_ok : checkTreeNode 12 85 10 [1,5,0,8,7,0,3,0,2,9,4] [] [] t53556 = true := by
  decide +kernel
def t53555 : CertTree := (.dual 48 [(2,p 0xb96a48b5205a8e4c8314398834518828c2),(1,p 0x5cb5245a9044731431882c418820c2),(2,p 0x5cb5245a90447314318824418820c2),(3,p 0x172d491e318a1c318818c2),(1,p 0xb528318c)] [])
theorem t53555_ok : checkTreeNode 12 85 10 [1,5,0,8,7,0,3,9,2,0,4] [] [] t53555 = true := by
  decide +kernel
def t53554 : CertTree := (.branch false t89489 [(2,t89490),(7,t89491),(9,t89492)])
theorem t53554_ok : checkTreeNode 12 85 10 [1,5,0,8,7,9,3,0,2,0,4] [] [] t53554 = true := by
  dsimp only [t53554, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t89489_ok,t89490_ok,t89491_ok,t89492_ok]
  decide +kernel
def t53553 : CertTree := (.conflictDup 0 3 3 5)
theorem t53553_ok : checkTreeNode 12 85 10 [1,5,9,8,7,0,3,0,2,0,4] [] [] t53553 = true := by
  decide +kernel
def t53552 : CertTree := (.dual 48 [(2,p 0x172d492e5a0e4c8314398834518828c2),(1,p 0x172d492e4a0e44731431882c418820c2),(2,p 0x172d492e420e447314318824418820c2),(3,p 0xb96a49121071e318a1c318818c2),(1,p 0x16a508420318c)] [])
theorem t53552_ok : checkTreeNode 12 85 10 [1,5,0,8,7,0,3,0,2,0,4] [9] [] t53552 = true := by
  decide +kernel
def t53551 : CertTree := (.conflictDup 6 8 9 11)
theorem t53551_ok : checkTreeNode 12 85 10 [1,5,0,7,0,0,3,9,2,8,4] [] [] t53551 = true := by
  decide +kernel
def t53550 : CertTree := (.conflictDup 5 7 9 11)
theorem t53550_ok : checkTreeNode 12 85 10 [1,5,0,7,0,9,3,0,2,8,4] [] [] t53550 = true := by
  decide +kernel
def t53549 : CertTree := (.advance 8 10 t89488)
theorem t53549_ok : checkTreeNode 12 85 10 [1,5,0,7,9,0,3,0,2,8,4] [] [] t53549 = true := by
  dsimp only [t53549, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t89488_ok]
  decide +kernel
def t53548 : CertTree := (.conflictDup 1 3 8 11)
theorem t53548_ok : checkTreeNode 12 85 10 [1,5,9,7,0,0,3,0,2,8,4] [] [] t53548 = true := by
  decide +kernel
def t53547 : CertTree := (.dual 48 [(2,p 0x5cb41c9a2394834518828c2),(1,p 0x5c941c89e31482c418820c2),(2,p 0x5c841c89e314824418820c2),(3,p 0x44841c79a29481c318818c2),(1,p 0x21081a294a)] [])
theorem t53547_ok : checkTreeNode 12 85 10 [1,5,0,7,0,0,3,0,2,8,4] [9] [] t53547 = true := by
  decide +kernel
def t53546 : CertTree := (.conflictDup 5 7 8 10)
theorem t53546_ok : checkTreeNode 12 85 10 [1,5,0,7,0,8,3,0,2,9,4] [] [] t53546 = true := by
  decide +kernel
def t53545 : CertTree := (.conflictDup 5 7 7 9)
theorem t53545_ok : checkTreeNode 12 85 10 [1,5,0,7,0,8,3,9,2,0,4] [] [] t53545 = true := by
  decide +kernel
def t53544 : CertTree := (.branch false t89484 [(2,t89485),(7,t89486),(9,t89487)])
theorem t53544_ok : checkTreeNode 12 85 10 [1,5,0,7,9,8,3,0,2,0,4] [] [] t53544 = true := by
  dsimp only [t53544, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t89484_ok,t89485_ok,t89486_ok,t89487_ok]
  decide +kernel
def t53543 : CertTree := (.dual 4 [(1,p 0xb96a49325071e2948)] [])
theorem t53543_ok : checkTreeNode 12 85 10 [1,5,9,7,0,8,3,0,2,0,4] [] [] t53543 = true := by
  decide +kernel
def t53542 : CertTree := (.dual 48 [(2,p 0x172d492e5a0e250622394834518828c2),(1,p 0x172d492e4a0e21061e31482c418820c2),(2,p 0x172d492e420e21061e314824418820c2),(3,p 0xb96a49121071a29481c318818c2),(1,p 0x16a508420294a)] [])
theorem t53542_ok : checkTreeNode 12 85 10 [1,5,0,7,0,8,3,0,2,0,4] [9] [] t53542 = true := by
  decide +kernel
def t53541 : CertTree := (.conflictDup 3 5 8 11)
theorem t53541_ok : checkTreeNode 12 85 10 [1,5,0,7,8,0,3,0,2,9,4] [] [] t53541 = true := by
  decide +kernel
def t53540 : CertTree := (.dual 48 [(2,p 0xb96a48b5205a8e4c8314398834518828c2),(1,p 0x5cb5245a9044731431882c418820c2),(2,p 0x5cb5245a90447314318824418820c2),(3,p 0x172d491e318a1c318818c2),(1,p 0xb528318c)] [])
theorem t53540_ok : checkTreeNode 12 85 10 [1,5,0,7,8,0,3,9,2,0,4] [] [] t53540 = true := by
  decide +kernel
def t53539 : CertTree := (.branch false t89480 [(2,t89481),(7,t89482),(9,t89483)])
theorem t53539_ok : checkTreeNode 12 85 10 [1,5,0,7,8,9,3,0,2,0,4] [] [] t53539 = true := by
  dsimp only [t53539, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t89480_ok,t89481_ok,t89482_ok,t89483_ok]
  decide +kernel
def t53538 : CertTree := (.conflictDup 0 3 3 5)
theorem t53538_ok : checkTreeNode 12 85 10 [1,5,9,7,8,0,3,0,2,0,4] [] [] t53538 = true := by
  decide +kernel
def t53537 : CertTree := (.dual 48 [(2,p 0x172d492e5a0e4c8314398834518828c2),(1,p 0x172d492e4a0e44731431882c418820c2),(2,p 0x172d492e420e447314318824418820c2),(3,p 0xb96a49121071e318a1c318818c2),(1,p 0x16a508420318c)] [])
theorem t53537_ok : checkTreeNode 12 85 10 [1,5,0,7,8,0,3,0,2,0,4] [9] [] t53537 = true := by
  decide +kernel
def t28528 : CertTree := (.branch false t53599 [(2,t53600),(3,t53601),(4,t53602),(7,t53603),(9,t53604)])
theorem t28528_ok : checkTreeNode 12 85 9 [1,6,0,0,0,5,3,0,2,0,4] [] [] t28528 = true := by
  dsimp only [t28528, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t53599_ok,t53600_ok,t53601_ok,t53602_ok,t53603_ok,t53604_ok]
  decide +kernel
def t28527 : CertTree := (.branch false t53594 [(2,t53595),(3,t53596),(5,t53597),(7,t53598)])
theorem t28527_ok : checkTreeNode 12 85 9 [1,6,0,0,5,0,3,0,2,8,4] [] [] t28527 = true := by
  dsimp only [t28527, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t53594_ok,t53595_ok,t53596_ok,t53597_ok,t53598_ok]
  decide +kernel
def t28526 : CertTree := (.dual 48 [(2,p 0x172d4916a40b51c990628f34518828c2),(1,p 0xb96a48b52088e628d2c418820c2),(2,p 0xb96a48b52088e628d24418820c2),(3,p 0x5cb52478c628b1c318818c2),(1,p 0x16a5063182108)] [])
theorem t28526_ok : checkTreeNode 12 85 9 [1,6,0,0,5,0,3,8,2,0,4] [] [] t28526 = true := by
  decide +kernel
def t28525 : CertTree := (.dual 10002 [(244,p 0x172d492e5a0e290612828f3c618830c2),(244,p 0x172d492e5a0e250612828f34518828c2),(488,p 0x5cb524992838d1c318818c2),(487,p 0x172d4912840d1c318818c2),(488,p 0x172d4912840b1c318818c2)] [])
theorem t28525_ok : checkTreeNode 12 85 9 [1,6,0,0,5,8,3,0,2,0,4] [] [] t28525 = true := by
  decide +kernel
def t28524 : CertTree := (.branch false t53589 [(2,t53590),(5,t53591),(7,t53592),(9,t53593)])
theorem t28524_ok : checkTreeNode 12 85 9 [1,6,0,8,5,0,3,0,2,0,4] [] [] t28524 = true := by
  dsimp only [t28524, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t53589_ok,t53590_ok,t53591_ok,t53592_ok,t53593_ok]
  decide +kernel
def t28523 : CertTree := (.dual 9998 [(263,p 0x172d492a4a0e3c731478a41852082902),(263,p 0x172d492a4a0e3c731458841842082102),(263,p 0x172d49264a0e3c731458841842082102),(1579,p 0x5cb524992838f1cc5162106)] [])
theorem t28523_ok : checkTreeNode 12 85 9 [1,6,8,0,5,0,3,0,2,0,4] [] [] t28523 = true := by
  decide +kernel
def t28522 : CertTree := (.dual 48 [(2,p 0x2e5a925cb41c990628f34518828c2),(1,p 0x2e5a925c941c88e628d2c418820c2),(2,p 0x2e5a925c841c88e628d24418820c2),(3,p 0x2e5a9244841c78c628b1c318818c2),(1,p 0x2d4a1084063182108)] [])
theorem t28522_ok : checkTreeNode 12 85 9 [1,6,0,0,5,0,3,0,2,0,4] [8] [] t28522 = true := by
  decide +kernel
def t28521 : CertTree := (.branch false t53584 [(2,t53585),(4,t53586),(5,t53587),(7,t53588)])
theorem t28521_ok : checkTreeNode 12 85 9 [1,6,0,5,0,0,3,0,2,8,4] [] [] t28521 = true := by
  dsimp only [t28521, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t53584_ok,t53585_ok,t53586_ok,t53587_ok,t53588_ok]
  decide +kernel
def t28520 : CertTree := (.dual 48 [(2,p 0x172d4916a40b51c9a2394834518828c2),(1,p 0xb96a48b52089e31482c418820c2),(2,p 0xb96a48b52089e314824418820c2),(3,p 0x5cb52479a29481c318818c2),(1,p 0x2d4a1a294a)] [])
theorem t28520_ok : checkTreeNode 12 85 9 [1,6,0,5,0,0,3,8,2,0,4] [] [] t28520 = true := by
  decide +kernel
def t28519 : CertTree := (.branch false t53579 [(2,t53580),(4,t53581),(7,t53582),(9,t53583)])
theorem t28519_ok : checkTreeNode 12 85 9 [1,6,0,5,0,8,3,0,2,0,4] [] [] t28519 = true := by
  dsimp only [t28519, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t53579_ok,t53580_ok,t53581_ok,t53582_ok,t53583_ok]
  decide +kernel
def t28518 : CertTree := (.dual 25 [(2,p 0x172d492e5a0e4c731439882c518828c2),(1,p 0x172d492a4a0e3c731439882c418820c2),(3,p 0xa528318c)] [])
theorem t28518_ok : checkTreeNode 12 85 9 [1,6,0,5,8,0,3,0,2,0,4] [] [] t28518 = true := by
  decide +kernel
def t28517 : CertTree := (.dual 4 [(1,p 0x2e5a924c941c79e2948)] [])
theorem t28517_ok : checkTreeNode 12 85 9 [1,6,8,5,0,0,3,0,2,0,4] [] [] t28517 = true := by
  decide +kernel
def t28516 : CertTree := (.dual 48 [(2,p 0x2e5a925cb41c9a2394834518828c2),(1,p 0x2e5a925c941c89e31482c418820c2),(2,p 0x2e5a925c841c89e314824418820c2),(3,p 0x2e5a9244841c79a29481c318818c2),(1,p 0x5a9421081a294a)] [])
theorem t28516_ok : checkTreeNode 12 85 9 [1,6,0,5,0,0,3,0,2,0,4] [8] [] t28516 = true := by
  decide +kernel
def t28515 : CertTree := (.conflictDup 6 8 9 11)
theorem t28515_ok : checkTreeNode 12 85 9 [1,5,0,0,0,0,3,8,2,7,4] [] [] t28515 = true := by
  decide +kernel
def t28514 : CertTree := (.conflictDup 5 7 9 11)
theorem t28514_ok : checkTreeNode 12 85 9 [1,5,0,0,0,8,3,0,2,7,4] [] [] t28514 = true := by
  decide +kernel
def t28513 : CertTree := (.advance 8 10 t53578)
theorem t28513_ok : checkTreeNode 12 85 9 [1,5,0,0,8,0,3,0,2,7,4] [] [] t28513 = true := by
  dsimp only [t28513, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t53578_ok]
  decide +kernel
def t28512 : CertTree := (.advance 8 10 t53577)
theorem t28512_ok : checkTreeNode 12 85 9 [1,5,0,8,0,0,3,0,2,7,4] [] [] t28512 = true := by
  dsimp only [t28512, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t53577_ok]
  decide +kernel
def t28511 : CertTree := (.conflictDup 1 3 8 11)
theorem t28511_ok : checkTreeNode 12 85 9 [1,5,8,0,0,0,3,0,2,7,4] [] [] t28511 = true := by
  decide +kernel
def t28510 : CertTree := (.dual 48 [(2,p 0xb96839344f34518828c2),(1,p 0xb9283913cd2c418820c2),(2,p 0xb9083913cd24418820c2),(3,p 0x890838f34b1c318818c2),(1,p 0x84206962108)] [])
theorem t28510_ok : checkTreeNode 12 85 9 [1,5,0,0,0,0,3,0,2,7,4] [8] [] t28510 = true := by
  decide +kernel
def t28509 : CertTree := (.conflictDup 5 7 8 10)
theorem t28509_ok : checkTreeNode 12 85 9 [1,5,0,0,0,7,3,0,2,8,4] [] [] t28509 = true := by
  decide +kernel
def t28508 : CertTree := (.conflictDup 5 7 7 9)
theorem t28508_ok : checkTreeNode 12 85 9 [1,5,0,0,0,7,3,8,2,0,4] [] [] t28508 = true := by
  decide +kernel
def t28507 : CertTree := (.branch false t53572 [(2,t53573),(3,t53574),(7,t53575),(9,t53576)])
theorem t28507_ok : checkTreeNode 12 85 9 [1,5,0,0,8,7,3,0,2,0,4] [] [] t28507 = true := by
  dsimp only [t28507, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t53572_ok,t53573_ok,t53574_ok,t53575_ok,t53576_ok]
  decide +kernel
def t28506 : CertTree := (.branch false t53567 [(2,t53568),(4,t53569),(7,t53570),(9,t53571)])
theorem t28506_ok : checkTreeNode 12 85 9 [1,5,0,8,0,7,3,0,2,0,4] [] [] t28506 = true := by
  dsimp only [t28506, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t53567_ok,t53568_ok,t53569_ok,t53570_ok,t53571_ok]
  decide +kernel
def t28505 : CertTree := (.dual 10003 [(143,p 0x172d492e5a0e2d062678e41872083902),(1143,p 0x172d49264a0e21061e58841842082102),(643,p 0x2e5a924c841c7922106),(357,p 0xb96a4884207922106)] [])
theorem t28505_ok : checkTreeNode 12 85 9 [1,5,8,0,0,7,3,0,2,0,4] [] [] t28505 = true := by
  decide +kernel
def t28504 : CertTree := (.dual 48 [(2,p 0x2e5a925cb41c4a0c44f34518828c2),(1,p 0x2e5a925c941c420c3cd2c418820c2),(2,p 0x2e5a925c841c420c3cd24418820c2),(3,p 0x172d4922420e34b1c318818c2),(1,p 0x5a942108162108)] [])
theorem t28504_ok : checkTreeNode 12 85 9 [1,5,0,0,0,7,3,0,2,0,4] [8] [] t28504 = true := by
  decide +kernel
def t28503 : CertTree := (.branch false t53562 [(2,t53563),(3,t53564),(5,t53565),(7,t53566)])
theorem t28503_ok : checkTreeNode 12 85 9 [1,5,0,0,7,0,3,0,2,8,4] [] [] t28503 = true := by
  dsimp only [t28503, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t53562_ok,t53563_ok,t53564_ok,t53565_ok,t53566_ok]
  decide +kernel
def t28502 : CertTree := (.dual 48 [(2,p 0x172d4916a40b51c990628f34518828c2),(1,p 0xb96a48b52088e628d2c418820c2),(2,p 0xb96a48b52088e628d24418820c2),(3,p 0x5cb52478c628b1c318818c2),(1,p 0x16a5063182108)] [])
theorem t28502_ok : checkTreeNode 12 85 9 [1,5,0,0,7,0,3,8,2,0,4] [] [] t28502 = true := by
  decide +kernel
def t28501 : CertTree := (.branch false t53557 [(2,t53558),(3,t53559),(7,t53560),(9,t53561)])
theorem t28501_ok : checkTreeNode 12 85 9 [1,5,0,0,7,8,3,0,2,0,4] [] [] t28501 = true := by
  dsimp only [t28501, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t53557_ok,t53558_ok,t53559_ok,t53560_ok,t53561_ok]
  decide +kernel
def t28500 : CertTree := (.branch false t53552 [(2,t53553),(5,t53554),(7,t53555),(9,t53556)])
theorem t28500_ok : checkTreeNode 12 85 9 [1,5,0,8,7,0,3,0,2,0,4] [] [] t28500 = true := by
  dsimp only [t28500, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t53552_ok,t53553_ok,t53554_ok,t53555_ok,t53556_ok]
  decide +kernel
def t28499 : CertTree := (.dual 9998 [(263,p 0x172d492a4a0e3c731478a41852082902),(263,p 0x172d492a4a0e3c731458841842082102),(263,p 0x172d49264a0e3c731458841842082102),(1579,p 0x5cb524992838f1cc5162106)] [])
theorem t28499_ok : checkTreeNode 12 85 9 [1,5,8,0,7,0,3,0,2,0,4] [] [] t28499 = true := by
  decide +kernel
def t28498 : CertTree := (.dual 48 [(2,p 0x2e5a925cb41c990628f34518828c2),(1,p 0x2e5a925c941c88e628d2c418820c2),(2,p 0x2e5a925c841c88e628d24418820c2),(3,p 0x2e5a9244841c78c628b1c318818c2),(1,p 0x2d4a1084063182108)] [])
theorem t28498_ok : checkTreeNode 12 85 9 [1,5,0,0,7,0,3,0,2,0,4] [8] [] t28498 = true := by
  decide +kernel
def t28497 : CertTree := (.branch false t53547 [(2,t53548),(4,t53549),(5,t53550),(7,t53551)])
theorem t28497_ok : checkTreeNode 12 85 9 [1,5,0,7,0,0,3,0,2,8,4] [] [] t28497 = true := by
  dsimp only [t28497, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t53547_ok,t53548_ok,t53549_ok,t53550_ok,t53551_ok]
  decide +kernel
def t28496 : CertTree := (.dual 48 [(2,p 0x172d4916a40b51c9a2394834518828c2),(1,p 0xb96a48b52089e31482c418820c2),(2,p 0xb96a48b52089e314824418820c2),(3,p 0x5cb52479a29481c318818c2),(1,p 0x2d4a1a294a)] [])
theorem t28496_ok : checkTreeNode 12 85 9 [1,5,0,7,0,0,3,8,2,0,4] [] [] t28496 = true := by
  decide +kernel
def t28495 : CertTree := (.branch false t53542 [(2,t53543),(4,t53544),(7,t53545),(9,t53546)])
theorem t28495_ok : checkTreeNode 12 85 9 [1,5,0,7,0,8,3,0,2,0,4] [] [] t28495 = true := by
  dsimp only [t28495, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t53542_ok,t53543_ok,t53544_ok,t53545_ok,t53546_ok]
  decide +kernel
def t28494 : CertTree := (.branch false t53537 [(2,t53538),(5,t53539),(7,t53540),(9,t53541)])
theorem t28494_ok : checkTreeNode 12 85 9 [1,5,0,7,8,0,3,0,2,0,4] [] [] t28494 = true := by
  dsimp only [t28494, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t53537_ok,t53538_ok,t53539_ok,t53540_ok,t53541_ok]
  decide +kernel
def t28493 : CertTree := (.dual 4 [(1,p 0x2e5a924c941c79e2948)] [])
theorem t28493_ok : checkTreeNode 12 85 9 [1,5,8,7,0,0,3,0,2,0,4] [] [] t28493 = true := by
  decide +kernel
def t28492 : CertTree := (.dual 48 [(2,p 0x2e5a925cb41c9a2394834518828c2),(1,p 0x2e5a925c941c89e31482c418820c2),(2,p 0x2e5a925c841c89e314824418820c2),(3,p 0x2e5a9244841c79a29481c318818c2),(1,p 0x5a9421081a294a)] [])
theorem t28492_ok : checkTreeNode 12 85 9 [1,5,0,7,0,0,3,0,2,0,4] [8] [] t28492 = true := by
  decide +kernel
def t14390 : CertTree := (.advance 5 7 t28528)
theorem t14390_ok : checkTreeNode 12 85 8 [1,6,0,0,0,5,3,0,2,0,4] [] [] t14390 = true := by
  dsimp only [t14390, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t28528_ok]
  decide +kernel
def t14389 : CertTree := (.conflictDup 6 8 9 11)
theorem t14389_ok : checkTreeNode 12 85 8 [1,0,0,0,5,0,3,7,2,6,4] [] [] t14389 = true := by
  decide +kernel
def t14388 : CertTree := (.conflictDup 5 7 9 11)
theorem t14388_ok : checkTreeNode 12 85 8 [1,0,0,0,5,7,3,0,2,6,4] [] [] t14388 = true := by
  decide +kernel
def t14387 : CertTree := (.conflictDup 3 5 8 11)
theorem t14387_ok : checkTreeNode 12 85 8 [1,0,0,7,5,0,3,0,2,6,4] [] [] t14387 = true := by
  decide +kernel
def t14386 : CertTree := (.dual 10001 [(1667,p 0x54941c78e628b14830e1882),(833,p 0x44841c78e628b14830e1882)] [])
theorem t14386_ok : checkTreeNode 12 85 8 [1,0,7,0,5,0,3,0,2,6,4] [] [] t14386 = true := by
  decide +kernel
def t14385 : CertTree := (.conflictDup 0 2 8 10)
theorem t14385_ok : checkTreeNode 12 85 8 [1,7,0,0,5,0,3,0,2,6,4] [] [] t14385 = true := by
  decide +kernel
def t14384 : CertTree := (.dual 48 [(2,p 0xb96839320c51e6962882),(1,p 0xb9283911cc51a5922082),(2,p 0xb9083911cc51a4922082),(3,p 0x890838f18c51638e1882),(1,p 0x8420318c10840a1082)] [])
theorem t14384_ok : checkTreeNode 12 85 8 [1,0,0,0,5,0,3,0,2,6,4] [7] [] t14384 = true := by
  decide +kernel
def t14383 : CertTree := (.branch false t28522 [(2,t28523),(3,t28524),(5,t28525),(7,t28526),(9,t28527)])
theorem t14383_ok : checkTreeNode 12 85 8 [1,6,0,0,5,0,3,0,2,0,4] [] [] t14383 = true := by
  dsimp only [t14383, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t28522_ok,t28523_ok,t28524_ok,t28525_ok,t28526_ok,t28527_ok]
  decide +kernel
def t14382 : CertTree := (.branch false t28516 [(2,t28517),(4,t28518),(5,t28519),(7,t28520),(9,t28521)])
theorem t14382_ok : checkTreeNode 12 85 8 [1,6,0,5,0,0,3,0,2,0,4] [] [] t14382 = true := by
  dsimp only [t14382, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t28516_ok,t28517_ok,t28518_ok,t28519_ok,t28520_ok,t28521_ok]
  decide +kernel
def t14381 : CertTree := (.conflictDup 6 8 9 11)
theorem t14381_ok : checkTreeNode 12 85 8 [1,0,5,0,0,0,3,7,2,6,4] [] [] t14381 = true := by
  decide +kernel
def t14380 : CertTree := (.conflictDup 5 7 9 11)
theorem t14380_ok : checkTreeNode 12 85 8 [1,0,5,0,0,7,3,0,2,6,4] [] [] t14380 = true := by
  decide +kernel
def t14379 : CertTree := (.dual 10001 [(1667,p 0x54941c78e628b14830e1882),(833,p 0x44841c78e628b14830e1882)] [])
theorem t14379_ok : checkTreeNode 12 85 8 [1,0,5,0,7,0,3,0,2,6,4] [] [] t14379 = true := by
  decide +kernel
def t14378 : CertTree := (.conflictDup 2 4 8 11)
theorem t14378_ok : checkTreeNode 12 85 8 [1,0,5,7,0,0,3,0,2,6,4] [] [] t14378 = true := by
  decide +kernel
def t14377 : CertTree := (.conflictDup 1 3 8 11)
theorem t14377_ok : checkTreeNode 12 85 8 [1,7,5,0,0,0,3,0,2,6,4] [] [] t14377 = true := by
  decide +kernel
def t14376 : CertTree := (.dual 48 [(2,p 0xb96839344f1883162882),(1,p 0xb9283913cd1483122082),(2,p 0xb9083913cd1083122082),(3,p 0x22420e3cd14840e1882),(1,p 0x421034b10840a1082)] [])
theorem t14376_ok : checkTreeNode 12 85 8 [1,0,5,0,0,0,3,0,2,6,4] [7] [] t14376 = true := by
  decide +kernel
def t14375 : CertTree := (.branch false t28510 [(2,t28511),(3,t28512),(4,t28513),(5,t28514),(7,t28515)])
theorem t14375_ok : checkTreeNode 12 85 8 [1,5,0,0,0,0,3,0,2,7,4] [] [] t14375 = true := by
  dsimp only [t14375, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t28510_ok,t28511_ok,t28512_ok,t28513_ok,t28514_ok,t28515_ok]
  decide +kernel
def t14374 : CertTree := (.dual 48 [(2,p 0x2e5a922d4816a39344f34518828c2),(1,p 0x172d4916a4113cd2c418820c2),(2,p 0x172d4916a4113cd24418820c2),(3,p 0xb96a48f34b1c318818c2),(1,p 0xb5286962108)] [])
theorem t14374_ok : checkTreeNode 12 85 8 [1,5,0,0,0,0,3,7,2,0,4] [] [] t14374 = true := by
  decide +kernel
def t14373 : CertTree := (.branch false t28504 [(2,t28505),(3,t28506),(4,t28507),(7,t28508),(9,t28509)])
theorem t14373_ok : checkTreeNode 12 85 8 [1,5,0,0,0,7,3,0,2,0,4] [] [] t14373 = true := by
  dsimp only [t14373, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t28504_ok,t28505_ok,t28506_ok,t28507_ok,t28508_ok,t28509_ok]
  decide +kernel
def t14372 : CertTree := (.branch false t28498 [(2,t28499),(3,t28500),(5,t28501),(7,t28502),(9,t28503)])
theorem t14372_ok : checkTreeNode 12 85 8 [1,5,0,0,7,0,3,0,2,0,4] [] [] t14372 = true := by
  dsimp only [t14372, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t28498_ok,t28499_ok,t28500_ok,t28501_ok,t28502_ok,t28503_ok]
  decide +kernel
def t14371 : CertTree := (.branch false t28492 [(2,t28493),(4,t28494),(5,t28495),(7,t28496),(9,t28497)])
theorem t14371_ok : checkTreeNode 12 85 8 [1,5,0,7,0,0,3,0,2,0,4] [] [] t14371 = true := by
  dsimp only [t14371, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t28492_ok,t28493_ok,t28494_ok,t28495_ok,t28496_ok,t28497_ok]
  decide +kernel
def t14370 : CertTree := (.dual 8 [(1,p 0x2e5a924c941c79e58841842082102),(1,p 0xb96a49325071e7962106)] [])
theorem t14370_ok : checkTreeNode 12 85 8 [1,5,7,0,0,0,3,0,2,0,4] [] [] t14370 = true := by
  decide +kernel
def t14369 : CertTree := (.dual 48 [(2,p 0x5cb524b96839344f34518828c2),(1,p 0x5cb524b9283913cd2c418820c2),(2,p 0x5cb524b9083913cd24418820c2),(3,p 0x5cb524890838f34b1c318818c2),(1,p 0x16a5084206962108)] [])
theorem t14369_ok : checkTreeNode 12 85 8 [1,5,0,0,0,0,3,0,2,0,4] [7] [] t14369 = true := by
  decide +kernel
def t6683 : CertTree := (.conflictDup 5 7 8 10)
theorem t6683_ok : checkTreeNode 12 85 7 [1,0,0,0,0,5,3,0,2,6,4] [] [] t6683 = true := by
  decide +kernel
def t6682 : CertTree := (.conflictDup 5 7 7 9)
theorem t6682_ok : checkTreeNode 12 85 7 [1,0,0,0,0,5,3,6,2,0,4] [] [] t6682 = true := by
  decide +kernel
def t6681 : CertTree := (.dual 10005 [(327,p 0x2e5a925cb41c5a0c29052279e3882),(390,p 0x2e5a925cb41c520c21051e6922082),(93,p 0x2e5a9221081238e1882),(841,p 0x2d4a1238a1082),(841,p 0xa52838a1082)] [])
theorem t6681_ok : checkTreeNode 12 85 7 [1,0,0,0,6,5,3,0,2,0,4] [] [] t6681 = true := by
  decide +kernel
def t6680 : CertTree := (.dual 10000 [(288,p 0x2e5a925ca41c4a0c3c72905922082),(1058,p 0x2e5a9254941c4a0c3c72905922082),(577,p 0xb96a48529438a1082),(385,p 0x294a0a1082)] [])
theorem t6680_ok : checkTreeNode 12 85 7 [1,0,0,6,0,5,3,0,2,0,4] [] [] t6680 = true := by
  decide +kernel
def t6679 : CertTree := (.dual 10000 [(172,p 0x2e5a925cb41c5a0c4cf1c831a3082),(345,p 0x2e5a925ca41c4a0c3cf1883122082),(345,p 0x2e5a9254941c4a0c3cd1483122082),(517,p 0x172d4926420e3c910830e1882),(518,p 0x5cb524421034910830e1882)] [])
theorem t6679_ok : checkTreeNode 12 85 7 [1,0,6,0,0,5,3,0,2,0,4] [] [] t6679 = true := by
  decide +kernel
def t6678 : CertTree := (.advance 0 2 t14390)
theorem t6678_ok : checkTreeNode 12 85 7 [1,6,0,0,0,5,3,0,2,0,4] [] [] t6678 = true := by
  dsimp only [t6678, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t14390_ok]
  decide +kernel
def t6677 : CertTree := (.dual 48 [(2,p 0x5cb524b96838941889e6962882),(1,p 0x5cb524b92838841879a5922082),(2,p 0x5cb524b90838841879a4922082),(3,p 0x2e5a9244841c69638e1882),(1,p 0x2d4a10840b10840a1082)] [])
theorem t6677_ok : checkTreeNode 12 85 7 [1,0,0,0,0,5,3,0,2,0,4] [6] [] t6677 = true := by
  decide +kernel
def t6676 : CertTree := (.branch false t14384 [(1,t14385),(2,t14386),(3,t14387),(5,t14388),(7,t14389)])
theorem t6676_ok : checkTreeNode 12 85 7 [1,0,0,0,5,0,3,0,2,6,4] [] [] t6676 = true := by
  dsimp only [t6676, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t14384_ok,t14385_ok,t14386_ok,t14387_ok,t14388_ok,t14389_ok]
  decide +kernel
def t6675 : CertTree := (.dual 48 [(2,p 0x2e5a922d4816a39320c51e6962882),(1,p 0x172d4916a4111cc51a5922082),(2,p 0x172d4916a4111cc51a4922082),(3,p 0xb96a48f18c51638e1882),(1,p 0xb528318c10840a1082)] [])
theorem t6675_ok : checkTreeNode 12 85 7 [1,0,0,0,5,0,3,6,2,0,4] [] [] t6675 = true := by
  decide +kernel
def t6674 : CertTree := (.dual 10005 [(327,p 0x2e5a925cb41c5a0c29052279e3882),(390,p 0x2e5a925cb41c520c21051e6922082),(93,p 0x2e5a9221081238e1882),(841,p 0x2d4a1238a1082),(841,p 0xa52838a1082)] [])
theorem t6674_ok : checkTreeNode 12 85 7 [1,0,0,0,5,6,3,0,2,0,4] [] [] t6674 = true := by
  decide +kernel
def t6673 : CertTree := (.dual 9998 [(476,p 0x2e5a925cb41c99062873106962882),(476,p 0x2e5a925cb41c98e62873106962882),(477,p 0xb96a48731838a1082)] [])
theorem t6673_ok : checkTreeNode 12 85 7 [1,0,0,6,5,0,3,0,2,0,4] [] [] t6673 = true := by
  decide +kernel
def t6672 : CertTree := (.dual 9998 [(256,p 0x2e5a925cb41c992628f1883162882),(770,p 0x2e5a9254941c78e628b14830e1882),(1025,p 0x2e5a924c841c78e628b14830e1882)] [])
theorem t6672_ok : checkTreeNode 12 85 7 [1,0,6,0,5,0,3,0,2,0,4] [] [] t6672 = true := by
  decide +kernel
def t6671 : CertTree := (.advance 0 2 t14383)
theorem t6671_ok : checkTreeNode 12 85 7 [1,6,0,0,5,0,3,0,2,0,4] [] [] t6671 = true := by
  dsimp only [t6671, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t14383_ok]
  decide +kernel
def t6670 : CertTree := (.dual 48 [(2,p 0x5cb524b96839320c51e6962882),(1,p 0x5cb524b9283911cc51a5922082),(2,p 0x5cb524b9083911cc51a4922082),(3,p 0x5cb524890838f18c51638e1882),(1,p 0x16a508420318c10840a1082)] [])
theorem t6670_ok : checkTreeNode 12 85 7 [1,0,0,0,5,0,3,0,2,0,4] [6] [] t6670 = true := by
  decide +kernel
def t6669 : CertTree := (.dual 10000 [(1111,p 0xb9683913c72905922082),(556,p 0xf2c529048a1082),(1111,p 0x34529438a1082)] [])
theorem t6669_ok : checkTreeNode 12 85 7 [1,0,0,5,0,0,3,0,2,6,4] [] [] t6669 = true := by
  decide +kernel
def t6668 : CertTree := (.dual 48 [(2,p 0x2e5a922d4816a3934472906962882),(1,p 0x172d4916a4113c62905922082),(2,p 0x172d4916a4113c62904922082),(3,p 0xb96a48f34529038e1882),(1,p 0x16a50d14a50a1082)] [])
theorem t6668_ok : checkTreeNode 12 85 7 [1,0,0,5,0,0,3,6,2,0,4] [] [] t6668 = true := by
  decide +kernel
def t6667 : CertTree := (.dual 10000 [(288,p 0x2e5a925ca41c4a0c3c72905922082),(1058,p 0x2e5a9254941c4a0c3c72905922082),(577,p 0xb96a48529438a1082),(385,p 0x294a0a1082)] [])
theorem t6667_ok : checkTreeNode 12 85 7 [1,0,0,5,0,6,3,0,2,0,4] [] [] t6667 = true := by
  decide +kernel
def t6666 : CertTree := (.dual 9998 [(476,p 0x2e5a925cb41c99062873106962882),(476,p 0x2e5a925cb41c98e62873106962882),(477,p 0xb96a48731838a1082)] [])
theorem t6666_ok : checkTreeNode 12 85 7 [1,0,0,5,6,0,3,0,2,0,4] [] [] t6666 = true := by
  decide +kernel
def t6665 : CertTree := (.dual 10000 [(568,p 0x2e5a925cb41ca9e39481ca3162882),(341,p 0x2e5a925c941c89e314814a3122082),(341,p 0x2e5a924c941c79a294814a3122082),(341,p 0xb96a48f14a50e1882)] [])
theorem t6665_ok : checkTreeNode 12 85 7 [1,0,6,5,0,0,3,0,2,0,4] [] [] t6665 = true := by
  decide +kernel
def t6664 : CertTree := (.advance 0 2 t14382)
theorem t6664_ok : checkTreeNode 12 85 7 [1,6,0,5,0,0,3,0,2,0,4] [] [] t6664 = true := by
  dsimp only [t6664, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t14382_ok]
  decide +kernel
def t6663 : CertTree := (.dual 48 [(2,p 0x5cb524b9683934472906962882),(1,p 0x5cb524b9283913c62905922082),(2,p 0x5cb524b9083913c62904922082),(3,p 0x5cb524890838f34529038e1882),(1,p 0x2d4a10840d14a50a1082)] [])
theorem t6663_ok : checkTreeNode 12 85 7 [1,0,0,5,0,0,3,0,2,0,4] [6] [] t6663 = true := by
  decide +kernel
def t6662 : CertTree := (.branch false t14376 [(1,t14377),(3,t14378),(4,t14379),(5,t14380),(7,t14381)])
theorem t6662_ok : checkTreeNode 12 85 7 [1,0,5,0,0,0,3,0,2,6,4] [] [] t6662 = true := by
  dsimp only [t6662, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t14376_ok,t14377_ok,t14378_ok,t14379_ok,t14380_ok,t14381_ok]
  decide +kernel
def t6661 : CertTree := (.dual 48 [(2,p 0x2e5a922d4816a39344f1883162882),(1,p 0x172d4916a4113cd1483122082),(2,p 0x172d4916a4113cd1083122082),(3,p 0x2e5a923cd14840e1882),(1,p 0x5a9434b10840a1082)] [])
theorem t6661_ok : checkTreeNode 12 85 7 [1,0,5,0,0,0,3,6,2,0,4] [] [] t6661 = true := by
  decide +kernel
def t6660 : CertTree := (.dual 10000 [(172,p 0x2e5a925cb41c5a0c4cf1c831a3082),(345,p 0x2e5a925ca41c4a0c3cf1883122082),(345,p 0x2e5a9254941c4a0c3cd1483122082),(517,p 0x172d4926420e3c910830e1882),(518,p 0x5cb524421034910830e1882)] [])
theorem t6660_ok : checkTreeNode 12 85 7 [1,0,5,0,0,6,3,0,2,0,4] [] [] t6660 = true := by
  decide +kernel
def t6659 : CertTree := (.dual 9998 [(256,p 0x2e5a925cb41c992628f1883162882),(770,p 0x2e5a9254941c78e628b14830e1882),(1025,p 0x2e5a924c841c78e628b14830e1882)] [])
theorem t6659_ok : checkTreeNode 12 85 7 [1,0,5,0,6,0,3,0,2,0,4] [] [] t6659 = true := by
  decide +kernel
def t6658 : CertTree := (.dual 10000 [(568,p 0x2e5a925cb41ca9e39481ca3162882),(341,p 0x2e5a925c941c89e314814a3122082),(341,p 0x2e5a924c941c79a294814a3122082),(341,p 0xb96a48f14a50e1882)] [])
theorem t6658_ok : checkTreeNode 12 85 7 [1,0,5,6,0,0,3,0,2,0,4] [] [] t6658 = true := by
  decide +kernel
def t6657 : CertTree := (.dual 10001 [(68,p 0x2e5a925cb41c99e58a41842082102),(405,p 0x2e5a924c941c89e58a41842082102),(608,p 0x2e5a924c941c79e58a41842082102),(811,p 0xb96a49325071e7962106),(405,p 0xb96a49325071e7922106),(135,p 0x172d491e5922106)] [])
theorem t6657_ok : checkTreeNode 12 85 7 [1,6,5,0,0,0,3,0,2,0,4] [] [] t6657 = true := by
  decide +kernel
def t6656 : CertTree := (.dual 48 [(2,p 0x5cb524b96839344f1883162882),(1,p 0x5cb524b9283913cd1483122082),(2,p 0x5cb524b9083913cd1083122082),(3,p 0x172d4922420e3cd14840e1882),(1,p 0xb528421034b10840a1082)] [])
theorem t6656_ok : checkTreeNode 12 85 7 [1,0,5,0,0,0,3,0,2,0,4] [6] [] t6656 = true := by
  decide +kernel
def t6655 : CertTree := (.branch false t14369 [(2,t14370),(3,t14371),(4,t14372),(5,t14373),(7,t14374),(9,t14375)])
theorem t6655_ok : checkTreeNode 12 85 7 [1,5,0,0,0,0,3,0,2,0,4] [] [] t6655 = true := by
  dsimp only [t6655, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t14369_ok,t14370_ok,t14371_ok,t14372_ok,t14373_ok,t14374_ok,t14375_ok]
  decide +kernel
def t2521 : CertTree := (.dual 10001 [(167,p 0x172d072679e6962882),(500,p 0x172d072679e5922082),(666,p 0x1525071e79658e1882),(334,p 0x1e59238a1082),(1166,p 0x1a59238a1082)] [])
theorem t2521_ok : checkTreeNode 12 85 6 [1,0,0,0,0,0,3,0,2,5,4] [] [] t2521 = true := by
  decide +kernel
def t2520 : CertTree := (.dual 48 [(2,p 0x5cb5245a902d472689e6962882),(1,p 0x2e5a922d482279a5922082),(2,p 0x2e5a922d482279a4922082),(3,p 0x172d491e69638e1882),(1,p 0x5a9434b10840a1082)] [])
theorem t2520_ok : checkTreeNode 12 85 6 [1,0,0,0,0,0,3,5,2,0,4] [] [] t2520 = true := by
  decide +kernel
def t2519 : CertTree := (.branch false t6677 [(1,t6678),(2,t6679),(3,t6680),(4,t6681),(7,t6682),(9,t6683)])
theorem t2519_ok : checkTreeNode 12 85 6 [1,0,0,0,0,5,3,0,2,0,4] [] [] t2519 = true := by
  dsimp only [t2519, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t6677_ok,t6678_ok,t6679_ok,t6680_ok,t6681_ok,t6682_ok,t6683_ok]
  decide +kernel
def t2518 : CertTree := (.branch false t6670 [(1,t6671),(2,t6672),(3,t6673),(5,t6674),(7,t6675),(9,t6676)])
theorem t2518_ok : checkTreeNode 12 85 6 [1,0,0,0,5,0,3,0,2,0,4] [] [] t2518 = true := by
  dsimp only [t2518, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t6670_ok,t6671_ok,t6672_ok,t6673_ok,t6674_ok,t6675_ok,t6676_ok]
  decide +kernel
def t2517 : CertTree := (.branch false t6663 [(1,t6664),(2,t6665),(4,t6666),(5,t6667),(7,t6668),(9,t6669)])
theorem t2517_ok : checkTreeNode 12 85 6 [1,0,0,5,0,0,3,0,2,0,4] [] [] t2517 = true := by
  dsimp only [t2517, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t6663_ok,t6664_ok,t6665_ok,t6666_ok,t6667_ok,t6668_ok,t6669_ok]
  decide +kernel
def t2516 : CertTree := (.branch false t6656 [(1,t6657),(3,t6658),(4,t6659),(5,t6660),(7,t6661),(9,t6662)])
theorem t2516_ok : checkTreeNode 12 85 6 [1,0,5,0,0,0,3,0,2,0,4] [] [] t2516 = true := by
  dsimp only [t2516, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t6656_ok,t6657_ok,t6658_ok,t6659_ok,t6660_ok,t6661_ok,t6662_ok]
  decide +kernel
def t2515 : CertTree := (.advance 0 2 t6655)
theorem t2515_ok : checkTreeNode 12 85 6 [1,5,0,0,0,0,3,0,2,0,4] [] [] t2515 = true := by
  dsimp only [t2515, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t6655_ok]
  decide +kernel
end Pure12L85
