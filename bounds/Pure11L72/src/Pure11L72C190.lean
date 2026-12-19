import Pure11L72C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000

namespace Pure11L72
open LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge
open LeapsInBounds.Golomb
def t230494 : CertTree := (.conflictDup 2 5 7 9)
theorem t230494_ok : checkTreeNode 11 72 19 [6,1,9,12,2,11,4,18,5,3] [] [] t230494 = true := by
  decide +kernel
def t230493 : CertTree := (.dual 30 [(1,p 0xa94838a418420a),(2,p 0x54a41c420c),(2,p 0x5210)] [])
theorem t230493_ok : checkTreeNode 11 72 19 [6,1,9,12,2,11,4,0,5,3] [18] [] t230493 = true := by
  decide +kernel
def t230492 : CertTree := (.conflictDup 4 6 6 10)
theorem t230492_ok : checkTreeNode 11 72 19 [6,1,14,10,2,18,4,5,8,3] [] [] t230492 = true := by
  decide +kernel
def t230491 : CertTree := (.dual 30 [(1,p 0xa9062873103186),(2,p 0x4473143188),(2,p 0x1e318a),(1,p 0x318c)] [])
theorem t230491_ok : checkTreeNode 11 72 19 [6,1,14,10,2,0,4,5,8,3] [18] [] t230491 = true := by
  decide +kernel
def t230490 : CertTree := (.conflictDup 1 5 6 10)
theorem t230490_ok : checkTreeNode 11 72 19 [8,1,5,18,2,11,4,12,7,3] [] [] t230490 = true := by
  decide +kernel
def t230489 : CertTree := (.dual 30 [(1,p 0x78c41852082902),(2,p 0x68a41842082102),(2,p 0x2908),(1,p 0x2108)] [])
theorem t230489_ok : checkTreeNode 11 72 19 [8,1,5,0,2,11,4,12,7,3] [18] [] t230489 = true := by
  decide +kernel
def t230488 : CertTree := (.conflictDup 2 4 6 10)
theorem t230488_ok : checkTreeNode 11 72 19 [5,1,8,18,2,11,4,12,7,3] [] [] t230488 = true := by
  decide +kernel
def t230487 : CertTree := (.dual 1 [] [])
theorem t230487_ok : checkTreeNode 11 72 19 [5,1,8,0,2,11,4,12,7,3] [18] [] t230487 = true := by
  decide +kernel
def t230171 : CertTree := (.branch false t230493 [(7,t230494)])
theorem t230171_ok : checkTreeNode 11 72 18 [6,1,9,12,2,11,4,0,5,3] [] [] t230171 = true := by
  dsimp only [t230171, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t230493_ok,t230494_ok]
  decide +kernel
def t230170 : CertTree := (.branch false t230491 [(5,t230492)])
theorem t230170_ok : checkTreeNode 11 72 18 [6,1,14,10,2,0,4,5,8,3] [] [] t230170 = true := by
  dsimp only [t230170, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t230491_ok,t230492_ok]
  decide +kernel
def t230169 : CertTree := (.branch false t230489 [(3,t230490)])
theorem t230169_ok : checkTreeNode 11 72 18 [8,1,5,0,2,11,4,12,7,3] [] [] t230169 = true := by
  dsimp only [t230169, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t230489_ok,t230490_ok]
  decide +kernel
def t230168 : CertTree := (.branch false t230487 [(3,t230488)])
theorem t230168_ok : checkTreeNode 11 72 18 [5,1,8,0,2,11,4,12,7,3] [] [] t230168 = true := by
  dsimp only [t230168, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t230487_ok,t230488_ok]
  decide +kernel
def t229461 : CertTree := (.conflictDup 2 4 6 10)
theorem t229461_ok : checkTreeNode 11 72 17 [6,1,16,10,2,9,4,14,5,3] [] [] t229461 = true := by
  decide +kernel
def t229460 : CertTree := (.dual 30 [(1,p 0x34518828c2),(2,p 0x2c418820c2),(2,p 0x1c318818c2)] [])
theorem t229460_ok : checkTreeNode 11 72 17 [6,1,0,10,2,9,4,14,5,3] [16] [] t229460 = true := by
  decide +kernel
def t229459 : CertTree := (.advance 4 7 t230171)
theorem t229459_ok : checkTreeNode 11 72 17 [6,1,9,12,2,11,4,0,5,3] [] [] t229459 = true := by
  dsimp only [t229459, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t230171_ok]
  decide +kernel
def t229458 : CertTree := (.advance 6 9 t230170)
theorem t229458_ok : checkTreeNode 11 72 17 [6,1,14,10,2,0,4,5,8,3] [] [] t229458 = true := by
  dsimp only [t229458, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t230170_ok]
  decide +kernel
def t229457 : CertTree := (.advance 4 7 t230169)
theorem t229457_ok : checkTreeNode 11 72 17 [8,1,5,0,2,11,4,12,7,3] [] [] t229457 = true := by
  dsimp only [t229457, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t230169_ok]
  decide +kernel
def t229456 : CertTree := (.advance 4 7 t230168)
theorem t229456_ok : checkTreeNode 11 72 17 [5,1,8,0,2,11,4,12,7,3] [] [] t229456 = true := by
  dsimp only [t229456, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t230168_ok]
  decide +kernel
def t229455 : CertTree := (.conflictDup 0 5 6 10)
theorem t229455_ok : checkTreeNode 11 72 17 [7,1,10,13,2,4,16,5,9,3] [] [] t229455 = true := by
  decide +kernel
def t229454 : CertTree := (.dual 30 [(1,p 0xa94730839439c8),(2,p 0x54839839ca),(2,p 0x1e39cc),(1,p 0x39ce)] [])
theorem t229454_ok : checkTreeNode 11 72 17 [7,1,10,13,2,4,0,5,9,3] [16] [] t229454 = true := by
  decide +kernel
def t227602 : CertTree := (.branch false t229460 [(2,t229461)])
theorem t227602_ok : checkTreeNode 11 72 16 [6,1,0,10,2,9,4,14,5,3] [] [] t227602 = true := by
  dsimp only [t227602, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t229460_ok,t229461_ok]
  decide +kernel
def t227601 : CertTree := (.advance 0 3 t229459)
theorem t227601_ok : checkTreeNode 11 72 16 [6,1,9,12,2,11,4,0,5,3] [] [] t227601 = true := by
  dsimp only [t227601, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t229459_ok]
  decide +kernel
def t227600 : CertTree := (.advance 7 10 t229458)
theorem t227600_ok : checkTreeNode 11 72 16 [6,1,14,10,2,0,4,5,8,3] [] [] t227600 = true := by
  dsimp only [t227600, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t229458_ok]
  decide +kernel
def t227599 : CertTree := (.advance 6 8 t229457)
theorem t227599_ok : checkTreeNode 11 72 16 [8,1,5,0,2,11,4,12,7,3] [] [] t227599 = true := by
  dsimp only [t227599, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t229457_ok]
  decide +kernel
def t227598 : CertTree := (.advance 6 8 t229456)
theorem t227598_ok : checkTreeNode 11 72 16 [5,1,8,0,2,11,4,12,7,3] [] [] t227598 = true := by
  dsimp only [t227598, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t229456_ok]
  decide +kernel
def t227597 : CertTree := (.conflictDup 2 5 7 10)
theorem t227597_ok : checkTreeNode 11 72 16 [5,1,15,7,2,10,4,13,8,3] [] [] t227597 = true := by
  decide +kernel
def t227596 : CertTree := (.dual 30 [(1,p 0x34518828c2),(2,p 0x2c418820c2),(2,p 0x1c318818c2)] [])
theorem t227596_ok : checkTreeNode 11 72 16 [5,1,0,7,2,10,4,13,8,3] [15] [] t227596 = true := by
  decide +kernel
def t227595 : CertTree := (.branch false t229454 [(6,t229455)])
theorem t227595_ok : checkTreeNode 11 72 16 [7,1,10,13,2,4,0,5,9,3] [] [] t227595 = true := by
  dsimp only [t227595, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t229454_ok,t229455_ok]
  decide +kernel
def t224148 : CertTree := (.advance 4 7 t227602)
theorem t224148_ok : checkTreeNode 11 72 15 [6,1,0,10,2,9,4,14,5,3] [] [] t224148 = true := by
  dsimp only [t224148, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t227602_ok]
  decide +kernel
def t224147 : CertTree := (.conflictDup 1 3 4 7)
theorem t224147_ok : checkTreeNode 11 72 15 [6,1,14,10,2,9,4,0,5,3] [] [] t224147 = true := by
  decide +kernel
def t224146 : CertTree := (.dual 30 [(1,p 0xa94838a418420a34518828c2),(2,p 0x54a41c420c2c418820c2),(2,p 0x52101c318818c2)] [])
theorem t224146_ok : checkTreeNode 11 72 15 [6,1,0,10,2,9,4,0,5,3] [14] [] t224146 = true := by
  decide +kernel
def t224145 : CertTree := (.advance 5 7 t227601)
theorem t224145_ok : checkTreeNode 11 72 15 [6,1,9,12,2,11,4,0,5,3] [] [] t224145 = true := by
  dsimp only [t224145, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t227601_ok]
  decide +kernel
def t224144 : CertTree := (.conflictDup 4 6 7 10)
theorem t224144_ok : checkTreeNode 11 72 15 [6,1,0,10,2,14,4,5,8,3] [] [] t224144 = true := by
  decide +kernel
def t224143 : CertTree := (.advance 1 3 t227600)
theorem t224143_ok : checkTreeNode 11 72 15 [6,1,14,10,2,0,4,5,8,3] [] [] t224143 = true := by
  dsimp only [t224143, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t227600_ok]
  decide +kernel
def t224142 : CertTree := (.dual 30 [(1,p 0x548314398834518828c2),(2,p 0x44731431882c418820c2),(2,p 0x1e318a1c318818c2),(1,p 0x318c)] [])
theorem t224142_ok : checkTreeNode 11 72 15 [6,1,0,10,2,0,4,5,8,3] [14] [] t224142 = true := by
  decide +kernel
def t224141 : CertTree := (.advance 5 7 t227599)
theorem t224141_ok : checkTreeNode 11 72 15 [8,1,5,0,2,11,4,12,7,3] [] [] t224141 = true := by
  dsimp only [t224141, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t227599_ok]
  decide +kernel
def t224140 : CertTree := (.advance 5 7 t227598)
theorem t224140_ok : checkTreeNode 11 72 15 [5,1,8,0,2,11,4,12,7,3] [] [] t224140 = true := by
  dsimp only [t224140, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t227598_ok]
  decide +kernel
def t224139 : CertTree := (.branch false t227596 [(2,t227597)])
theorem t224139_ok : checkTreeNode 11 72 15 [5,1,0,7,2,10,4,13,8,3] [] [] t224139 = true := by
  dsimp only [t224139, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t227596_ok,t227597_ok]
  decide +kernel
def t224138 : CertTree := (.advance 3 5 t227595)
theorem t224138_ok : checkTreeNode 11 72 15 [7,1,10,13,2,4,0,5,9,3] [] [] t224138 = true := by
  dsimp only [t224138, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t227595_ok]
  decide +kernel
def t215979 : CertTree := (.branch false t224146 [(2,t224147),(7,t224148)])
theorem t215979_ok : checkTreeNode 11 72 14 [6,1,0,10,2,9,4,0,5,3] [] [] t215979 = true := by
  dsimp only [t215979, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t224146_ok,t224147_ok,t224148_ok]
  decide +kernel
def t215978 : CertTree := (.conflictDup 3 6 7 10)
theorem t215978_ok : checkTreeNode 11 72 14 [6,1,0,9,2,10,4,13,5,3] [] [] t215978 = true := by
  decide +kernel
def t215977 : CertTree := (.conflictDup 1 3 5 7)
theorem t215977_ok : checkTreeNode 11 72 14 [6,1,13,9,2,10,4,0,5,3] [] [] t215977 = true := by
  decide +kernel
def t215976 : CertTree := (.dual 30 [(1,p 0xa94838a418420a34518828c2),(2,p 0x54a41c420c2c418820c2),(2,p 0x52101c318818c2)] [])
theorem t215976_ok : checkTreeNode 11 72 14 [6,1,0,9,2,10,4,0,5,3] [13] [] t215976 = true := by
  decide +kernel
def t215975 : CertTree := (.advance 3 5 t224145)
theorem t215975_ok : checkTreeNode 11 72 14 [6,1,9,12,2,11,4,0,5,3] [] [] t215975 = true := by
  dsimp only [t215975, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t224145_ok]
  decide +kernel
def t215974 : CertTree := (.branch false t224142 [(2,t224143),(5,t224144)])
theorem t215974_ok : checkTreeNode 11 72 14 [6,1,0,10,2,0,4,5,8,3] [] [] t215974 = true := by
  dsimp only [t215974, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t224142_ok,t224143_ok,t224144_ok]
  decide +kernel
def t215973 : CertTree := (.advance 0 3 t224141)
theorem t215973_ok : checkTreeNode 11 72 14 [8,1,5,0,2,11,4,12,7,3] [] [] t215973 = true := by
  dsimp only [t215973, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t224141_ok]
  decide +kernel
def t215972 : CertTree := (.conflictDup 4 6 7 9)
theorem t215972_ok : checkTreeNode 11 72 14 [5,1,0,9,2,13,4,8,7,3] [] [] t215972 = true := by
  decide +kernel
def t215971 : CertTree := (.conflictDup 2 4 6 10)
theorem t215971_ok : checkTreeNode 11 72 14 [5,1,13,9,2,0,4,8,7,3] [] [] t215971 = true := by
  decide +kernel
def t215970 : CertTree := (.dual 30 [(1,p 0x548314398834518828c2),(2,p 0x44731431882c418820c2),(2,p 0x1e318a1c318818c2),(1,p 0x318c)] [])
theorem t215970_ok : checkTreeNode 11 72 14 [5,1,0,9,2,0,4,8,7,3] [13] [] t215970 = true := by
  decide +kernel
def t215969 : CertTree := (.advance 0 3 t224140)
theorem t215969_ok : checkTreeNode 11 72 14 [5,1,8,0,2,11,4,12,7,3] [] [] t215969 = true := by
  dsimp only [t215969, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t224140_ok]
  decide +kernel
def t215968 : CertTree := (.conflictDup 4 7 7 10)
theorem t215968_ok : checkTreeNode 11 72 14 [5,1,0,8,2,13,4,7,9,3] [] [] t215968 = true := by
  decide +kernel
def t215967 : CertTree := (.conflictDup 0 3 7 10)
theorem t215967_ok : checkTreeNode 11 72 14 [5,1,13,8,2,0,4,7,9,3] [] [] t215967 = true := by
  decide +kernel
def t215966 : CertTree := (.dual 30 [(1,p 0x548314398834518828c2),(2,p 0x44731431882c418820c2),(2,p 0x1e318a1c318818c2),(1,p 0x318c)] [])
theorem t215966_ok : checkTreeNode 11 72 14 [5,1,0,8,2,0,4,7,9,3] [13] [] t215966 = true := by
  decide +kernel
def t215965 : CertTree := (.advance 5 7 t224139)
theorem t215965_ok : checkTreeNode 11 72 14 [5,1,0,7,2,10,4,13,8,3] [] [] t215965 = true := by
  dsimp only [t215965, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t224139_ok]
  decide +kernel
def t215964 : CertTree := (.conflictDup 1 3 5 7)
theorem t215964_ok : checkTreeNode 11 72 14 [5,1,13,7,2,10,4,0,8,3] [] [] t215964 = true := by
  decide +kernel
def t215963 : CertTree := (.dual 30 [(1,p 0xa94838a418420a34518828c2),(2,p 0x54a41c420c2c418820c2),(2,p 0x52101c318818c2)] [])
theorem t215963_ok : checkTreeNode 11 72 14 [5,1,0,7,2,10,4,0,8,3] [13] [] t215963 = true := by
  decide +kernel
def t215962 : CertTree := (.conflictDup 5 7 7 10)
theorem t215962_ok : checkTreeNode 11 72 14 [7,1,10,0,2,4,13,5,9,3] [] [] t215962 = true := by
  decide +kernel
def t215961 : CertTree := (.advance 7 9 t224138)
theorem t215961_ok : checkTreeNode 11 72 14 [7,1,10,13,2,4,0,5,9,3] [] [] t215961 = true := by
  dsimp only [t215961, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t224138_ok]
  decide +kernel
def t215960 : CertTree := (.dual 30 [(1,p 0xa94730839478c41852082902),(2,p 0xa90730739468a41842082102),(2,p 0x3c73982908),(1,p 0x739c2108)] [])
theorem t215960_ok : checkTreeNode 11 72 14 [7,1,10,0,2,4,0,5,9,3] [13] [] t215960 = true := by
  decide +kernel
def t199430 : CertTree := (.advance 5 7 t215979)
theorem t199430_ok : checkTreeNode 11 72 13 [6,1,0,10,2,9,4,0,5,3] [] [] t199430 = true := by
  dsimp only [t199430, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t215979_ok]
  decide +kernel
def t199429 : CertTree := (.conflictDup 4 7 7 10)
theorem t199429_ok : checkTreeNode 11 72 13 [6,1,0,9,2,12,4,10,5,3] [] [] t199429 = true := by
  decide +kernel
def t199428 : CertTree := (.conflictDup 1 4 6 10)
theorem t199428_ok : checkTreeNode 11 72 13 [6,1,12,9,2,0,4,10,5,3] [] [] t199428 = true := by
  decide +kernel
def t199427 : CertTree := (.dual 30 [(1,p 0x548314398834518828c2),(2,p 0x44731431882c418820c2),(2,p 0x1e318a1c318818c2),(1,p 0x318c)] [])
theorem t199427_ok : checkTreeNode 11 72 13 [6,1,0,9,2,0,4,10,5,3] [12] [] t199427 = true := by
  decide +kernel
def t199426 : CertTree := (.branch false t215976 [(2,t215977),(7,t215978)])
theorem t199426_ok : checkTreeNode 11 72 13 [6,1,0,9,2,10,4,0,5,3] [] [] t199426 = true := by
  dsimp only [t199426, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t215976_ok,t215977_ok,t215978_ok]
  decide +kernel
def t199425 : CertTree := (.conflictDup 4 7 7 9)
theorem t199425_ok : checkTreeNode 11 72 13 [6,1,9,0,2,11,4,12,5,3] [] [] t199425 = true := by
  decide +kernel
def t199424 : CertTree := (.advance 4 6 t215975)
theorem t199424_ok : checkTreeNode 11 72 13 [6,1,9,12,2,11,4,0,5,3] [] [] t199424 = true := by
  dsimp only [t199424, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t215975_ok]
  decide +kernel
def t199423 : CertTree := (.dual 30 [(1,p 0x15290714830841478c41852082902),(2,p 0xa94838841868a41842082102),(2,p 0xa4202908),(1,p 0x2108)] [])
theorem t199423_ok : checkTreeNode 11 72 13 [6,1,9,0,2,11,4,0,5,3] [12] [] t199423 = true := by
  decide +kernel
def t199422 : CertTree := (.conflictDup 2 4 7 10)
theorem t199422_ok : checkTreeNode 11 72 13 [6,1,9,11,2,0,4,12,5,3] [] [] t199422 = true := by
  decide +kernel
def t199421 : CertTree := (.conflictDup 0 3 5 7)
theorem t199421_ok : checkTreeNode 11 72 13 [6,1,9,11,2,12,4,0,5,3] [] [] t199421 = true := by
  decide +kernel
def t199420 : CertTree := (.dual 30 [(1,p 0x54a41ca9062873103186),(2,p 0x2a520e4473143188),(2,p 0x29081e318a),(1,p 0x318c)] [])
theorem t199420_ok : checkTreeNode 11 72 13 [6,1,9,11,2,0,4,0,5,3] [12] [] t199420 = true := by
  decide +kernel
def t199419 : CertTree := (.advance 7 9 t215974)
theorem t199419_ok : checkTreeNode 11 72 13 [6,1,0,10,2,0,4,5,8,3] [] [] t199419 = true := by
  dsimp only [t199419, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t215974_ok]
  decide +kernel
def t199418 : CertTree := (.advance 4 6 t215973)
theorem t199418_ok : checkTreeNode 11 72 13 [8,1,5,0,2,11,4,12,7,3] [] [] t199418 = true := by
  dsimp only [t199418, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t215973_ok]
  decide +kernel
def t199417 : CertTree := (.conflictDup 2 4 4 7)
theorem t199417_ok : checkTreeNode 11 72 13 [8,1,5,12,2,11,4,0,7,3] [] [] t199417 = true := by
  decide +kernel
def t199416 : CertTree := (.dual 30 [(1,p 0x15290714830841478c41852082902),(2,p 0xa94838841868a41842082102),(2,p 0xa4202908),(1,p 0x2108)] [])
theorem t199416_ok : checkTreeNode 11 72 13 [8,1,5,0,2,11,4,0,7,3] [12] [] t199416 = true := by
  decide +kernel
def t199415 : CertTree := (.branch false t215970 [(2,t215971),(5,t215972)])
theorem t199415_ok : checkTreeNode 11 72 13 [5,1,0,9,2,0,4,8,7,3] [] [] t199415 = true := by
  dsimp only [t199415, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t215970_ok,t215971_ok,t215972_ok]
  decide +kernel
def t199414 : CertTree := (.conflictDup 4 7 7 9)
theorem t199414_ok : checkTreeNode 11 72 13 [5,1,8,0,2,12,4,11,7,3] [] [] t199414 = true := by
  decide +kernel
def t199413 : CertTree := (.conflictDup 1 4 7 10)
theorem t199413_ok : checkTreeNode 11 72 13 [5,1,8,12,2,0,4,11,7,3] [] [] t199413 = true := by
  decide +kernel
def t199412 : CertTree := (.dual 30 [(1,p 0x54831478c41852082902),(2,p 0x44731468a41842082102),(2,p 0x3c63142908),(1,p 0x63182108)] [])
theorem t199412_ok : checkTreeNode 11 72 13 [5,1,8,0,2,0,4,11,7,3] [12] [] t199412 = true := by
  decide +kernel
def t199411 : CertTree := (.advance 4 6 t215969)
theorem t199411_ok : checkTreeNode 11 72 13 [5,1,8,0,2,11,4,12,7,3] [] [] t199411 = true := by
  dsimp only [t199411, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t215969_ok]
  decide +kernel
def t199410 : CertTree := (.conflictDup 0 3 3 5)
theorem t199410_ok : checkTreeNode 11 72 13 [5,1,8,12,2,11,4,0,7,3] [] [] t199410 = true := by
  decide +kernel
def t199409 : CertTree := (.dual 30 [(1,p 0x15290714830841478c41852082902),(2,p 0xa94838841868a41842082102),(2,p 0xa4202908),(1,p 0x2108)] [])
theorem t199409_ok : checkTreeNode 11 72 13 [5,1,8,0,2,11,4,0,7,3] [12] [] t199409 = true := by
  decide +kernel
def t199408 : CertTree := (.branch false t215966 [(2,t215967),(5,t215968)])
theorem t199408_ok : checkTreeNode 11 72 13 [5,1,0,8,2,0,4,7,9,3] [] [] t199408 = true := by
  dsimp only [t199408, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t215966_ok,t215967_ok,t215968_ok]
  decide +kernel
def t199407 : CertTree := (.conflictDup 0 3 4 6)
theorem t199407_ok : checkTreeNode 11 72 13 [5,1,8,0,2,12,4,7,10,3] [] [] t199407 = true := by
  decide +kernel
def t199406 : CertTree := (.conflictDup 2 4 7 10)
theorem t199406_ok : checkTreeNode 11 72 13 [5,1,8,12,2,0,4,7,10,3] [] [] t199406 = true := by
  decide +kernel
def t199405 : CertTree := (.dual 30 [(1,p 0x54831478c41852082902),(2,p 0x44731468a41842082102),(2,p 0x3c63142908),(1,p 0x63182108)] [])
theorem t199405_ok : checkTreeNode 11 72 13 [5,1,8,0,2,0,4,7,10,3] [12] [] t199405 = true := by
  decide +kernel
def t199404 : CertTree := (.conflictDup 3 6 7 10)
theorem t199404_ok : checkTreeNode 11 72 13 [5,1,0,7,2,12,4,10,8,3] [] [] t199404 = true := by
  decide +kernel
def t199403 : CertTree := (.conflictDup 2 5 7 10)
theorem t199403_ok : checkTreeNode 11 72 13 [5,1,12,7,2,0,4,10,8,3] [] [] t199403 = true := by
  decide +kernel
def t199402 : CertTree := (.dual 30 [(1,p 0x548314398834518828c2),(2,p 0x44731431882c418820c2),(2,p 0x1e318a1c318818c2),(1,p 0x318c)] [])
theorem t199402_ok : checkTreeNode 11 72 13 [5,1,0,7,2,0,4,10,8,3] [12] [] t199402 = true := by
  decide +kernel
def t199401 : CertTree := (.branch false t215963 [(2,t215964),(7,t215965)])
theorem t199401_ok : checkTreeNode 11 72 13 [5,1,0,7,2,10,4,0,8,3] [] [] t199401 = true := by
  dsimp only [t199401, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t215963_ok,t215964_ok,t215965_ok]
  decide +kernel
def t199400 : CertTree := (.branch false t215960 [(3,t215961),(6,t215962)])
theorem t199400_ok : checkTreeNode 11 72 13 [7,1,10,0,2,4,0,5,9,3] [] [] t199400 = true := by
  dsimp only [t199400, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t215960_ok,t215961_ok,t215962_ok]
  decide +kernel
def t172190 : CertTree := (.conflictDup 4 7 7 10)
theorem t172190_ok : checkTreeNode 11 72 12 [6,1,0,10,2,11,4,9,5,3] [] [] t172190 = true := by
  decide +kernel
def t172189 : CertTree := (.conflictDup 2 4 6 10)
theorem t172189_ok : checkTreeNode 11 72 12 [6,1,11,10,2,0,4,9,5,3] [] [] t172189 = true := by
  decide +kernel
def t172188 : CertTree := (.dual 30 [(1,p 0x548314398834518828c2),(2,p 0x44731431882c418820c2),(2,p 0x1e318a1c318818c2),(1,p 0x318c)] [])
theorem t172188_ok : checkTreeNode 11 72 12 [6,1,0,10,2,0,4,9,5,3] [11] [] t172188 = true := by
  decide +kernel
def t172187 : CertTree := (.advance 3 5 t199430)
theorem t172187_ok : checkTreeNode 11 72 12 [6,1,0,10,2,9,4,0,5,3] [] [] t172187 = true := by
  dsimp only [t172187, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t199430_ok]
  decide +kernel
def t172186 : CertTree := (.branch false t199427 [(2,t199428),(5,t199429)])
theorem t172186_ok : checkTreeNode 11 72 12 [6,1,0,9,2,0,4,10,5,3] [] [] t172186 = true := by
  dsimp only [t172186, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t199427_ok,t199428_ok,t199429_ok]
  decide +kernel
def t172185 : CertTree := (.advance 4 6 t199426)
theorem t172185_ok : checkTreeNode 11 72 12 [6,1,0,9,2,10,4,0,5,3] [] [] t172185 = true := by
  dsimp only [t172185, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t199426_ok]
  decide +kernel
def t172184 : CertTree := (.conflictDup 0 3 7 9)
theorem t172184_ok : checkTreeNode 11 72 12 [6,1,9,0,2,0,4,11,5,3] [] [] t172184 = true := by
  decide +kernel
def t172183 : CertTree := (.branch false t199423 [(3,t199424),(7,t199425)])
theorem t172183_ok : checkTreeNode 11 72 12 [6,1,9,0,2,11,4,0,5,3] [] [] t172183 = true := by
  dsimp only [t172183, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t199423_ok,t199424_ok,t199425_ok]
  decide +kernel
def t172182 : CertTree := (.branch false t199420 [(5,t199421),(7,t199422)])
theorem t172182_ok : checkTreeNode 11 72 12 [6,1,9,11,2,0,4,0,5,3] [] [] t172182 = true := by
  dsimp only [t172182, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t199420_ok,t199421_ok,t199422_ok]
  decide +kernel
def t172181 : CertTree := (.dual 30 [(1,p 0x2a520e54831478c41852082902),(2,p 0x2a520e44731468a41842082102),(2,p 0x52103c63142908),(1,p 0x63182108)] [])
theorem t172181_ok : checkTreeNode 11 72 12 [6,1,9,0,2,0,4,0,5,3] [11] [] t172181 = true := by
  decide +kernel
def t172180 : CertTree := (.advance 3 5 t199419)
theorem t172180_ok : checkTreeNode 11 72 12 [6,1,0,10,2,0,4,5,8,3] [] [] t172180 = true := by
  dsimp only [t172180, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t199419_ok]
  decide +kernel
def t172179 : CertTree := (.dual 6 [(1,p 0x1e398a2c520c2904)] [])
theorem t172179_ok : checkTreeNode 11 72 12 [8,1,5,0,2,0,4,11,7,3] [] [] t172179 = true := by
  decide +kernel
def t172178 : CertTree := (.branch false t199416 [(3,t199417),(7,t199418)])
theorem t172178_ok : checkTreeNode 11 72 12 [8,1,5,0,2,11,4,0,7,3] [] [] t172178 = true := by
  dsimp only [t172178, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t199416_ok,t199417_ok,t199418_ok]
  decide +kernel
def t172177 : CertTree := (.dual 30 [(1,p 0x54a41ca9062873103186),(2,p 0x2a520e4473143188),(2,p 0x29081e318a),(1,p 0x318c)] [])
theorem t172177_ok : checkTreeNode 11 72 12 [8,1,5,11,2,0,4,0,7,3] [] [] t172177 = true := by
  decide +kernel
def t172176 : CertTree := (.dual 30 [(1,p 0x2a520e54831478c41852082902),(2,p 0x2a520e44731468a41842082102),(2,p 0x52103c63142908),(1,p 0x63182108)] [])
theorem t172176_ok : checkTreeNode 11 72 12 [8,1,5,0,2,0,4,0,7,3] [11] [] t172176 = true := by
  decide +kernel
def t172175 : CertTree := (.advance 6 8 t199415)
theorem t172175_ok : checkTreeNode 11 72 12 [5,1,0,9,2,0,4,8,7,3] [] [] t172175 = true := by
  dsimp only [t172175, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t199415_ok]
  decide +kernel
def t172174 : CertTree := (.branch false t199412 [(3,t199413),(5,t199414)])
theorem t172174_ok : checkTreeNode 11 72 12 [5,1,8,0,2,0,4,11,7,3] [] [] t172174 = true := by
  dsimp only [t172174, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t199412_ok,t199413_ok,t199414_ok]
  decide +kernel
def t172173 : CertTree := (.branch false t199409 [(3,t199410),(7,t199411)])
theorem t172173_ok : checkTreeNode 11 72 12 [5,1,8,0,2,11,4,0,7,3] [] [] t172173 = true := by
  dsimp only [t172173, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t199409_ok,t199410_ok,t199411_ok]
  decide +kernel
def t172172 : CertTree := (.dual 11 [(1,p 0x2a520e3c73143988),(1,p 0x2a4a0e3c73143188)] [])
theorem t172172_ok : checkTreeNode 11 72 12 [5,1,8,11,2,0,4,0,7,3] [] [] t172172 = true := by
  decide +kernel
def t172171 : CertTree := (.dual 30 [(1,p 0x2a520e54831478c41852082902),(2,p 0x2a520e44731468a41842082102),(2,p 0x52103c63142908),(1,p 0x63182108)] [])
theorem t172171_ok : checkTreeNode 11 72 12 [5,1,8,0,2,0,4,0,7,3] [11] [] t172171 = true := by
  decide +kernel
def t172170 : CertTree := (.advance 8 10 t199408)
theorem t172170_ok : checkTreeNode 11 72 12 [5,1,0,8,2,0,4,7,9,3] [] [] t172170 = true := by
  dsimp only [t172170, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t199408_ok]
  decide +kernel
def t172169 : CertTree := (.branch false t199405 [(3,t199406),(5,t199407)])
theorem t172169_ok : checkTreeNode 11 72 12 [5,1,8,0,2,0,4,7,10,3] [] [] t172169 = true := by
  dsimp only [t172169, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t199405_ok,t199406_ok,t199407_ok]
  decide +kernel
def t172168 : CertTree := (.branch false t199402 [(2,t199403),(5,t199404)])
theorem t172168_ok : checkTreeNode 11 72 12 [5,1,0,7,2,0,4,10,8,3] [] [] t172168 = true := by
  dsimp only [t172168, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t199402_ok,t199403_ok,t199404_ok]
  decide +kernel
def t172167 : CertTree := (.advance 4 6 t199401)
theorem t172167_ok : checkTreeNode 11 72 12 [5,1,0,7,2,10,4,0,8,3] [] [] t172167 = true := by
  dsimp only [t172167, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t199401_ok]
  decide +kernel
def t172166 : CertTree := (.conflictDup 4 6 8 10)
theorem t172166_ok : checkTreeNode 11 72 12 [5,1,0,7,2,11,4,8,10,3] [] [] t172166 = true := by
  decide +kernel
def t172165 : CertTree := (.conflictDup 1 5 7 10)
theorem t172165_ok : checkTreeNode 11 72 12 [5,1,11,7,2,0,4,8,10,3] [] [] t172165 = true := by
  decide +kernel
def t172164 : CertTree := (.dual 30 [(1,p 0x548314398834518828c2),(2,p 0x44731431882c418820c2),(2,p 0x1e318a1c318818c2),(1,p 0x318c)] [])
theorem t172164_ok : checkTreeNode 11 72 12 [5,1,0,7,2,0,4,8,10,3] [11] [] t172164 = true := by
  decide +kernel
def t172163 : CertTree := (.conflictDup 0 3 4 6)
theorem t172163_ok : checkTreeNode 11 72 12 [5,1,7,0,2,11,4,10,9,3] [] [] t172163 = true := by
  decide +kernel
def t172162 : CertTree := (.conflictDup 1 4 7 9)
theorem t172162_ok : checkTreeNode 11 72 12 [5,1,7,11,2,0,4,10,9,3] [] [] t172162 = true := by
  decide +kernel
def t172161 : CertTree := (.dual 30 [(1,p 0x54831478c41852082902),(2,p 0x44731468a41842082102),(2,p 0x3c63142908),(1,p 0x63182108)] [])
theorem t172161_ok : checkTreeNode 11 72 12 [5,1,7,0,2,0,4,10,9,3] [11] [] t172161 = true := by
  decide +kernel
def t172160 : CertTree := (.advance 8 10 t199400)
theorem t172160_ok : checkTreeNode 11 72 12 [7,1,10,0,2,4,0,5,9,3] [] [] t172160 = true := by
  dsimp only [t172160, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t199400_ok]
  decide +kernel
def t136916 : CertTree := (.conflictDup 5 7 7 9)
theorem t136916_ok : checkTreeNode 11 72 11 [6,1,0,0,2,10,4,9,5,3] [] [] t136916 = true := by
  decide +kernel
def t136915 : CertTree := (.branch false t172188 [(2,t172189),(5,t172190)])
theorem t136915_ok : checkTreeNode 11 72 11 [6,1,0,10,2,0,4,9,5,3] [] [] t136915 = true := by
  dsimp only [t136915, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t172188_ok,t172189_ok,t172190_ok]
  decide +kernel
def t136914 : CertTree := (.conflictDup 0 3 7 10)
theorem t136914_ok : checkTreeNode 11 72 11 [6,1,10,0,2,0,4,9,5,3] [] [] t136914 = true := by
  decide +kernel
def t136913 : CertTree := (.dual 30 [(1,p 0xa90628f34518828c2),(2,p 0x88e628d2c418820c2),(2,p 0x78c628b1c318818c2),(1,p 0x63182108)] [])
theorem t136913_ok : checkTreeNode 11 72 11 [6,1,0,0,2,0,4,9,5,3] [10] [] t136913 = true := by
  decide +kernel
def t136912 : CertTree := (.conflictDup 4 7 7 9)
theorem t136912_ok : checkTreeNode 11 72 11 [6,1,0,0,2,9,4,10,5,3] [] [] t136912 = true := by
  decide +kernel
def t136911 : CertTree := (.advance 4 6 t172187)
theorem t136911_ok : checkTreeNode 11 72 11 [6,1,0,10,2,9,4,0,5,3] [] [] t136911 = true := by
  dsimp only [t136911, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t172187_ok]
  decide +kernel
def t136910 : CertTree := (.conflictDup 1 3 4 6)
theorem t136910_ok : checkTreeNode 11 72 11 [6,1,10,0,2,9,4,0,5,3] [] [] t136910 = true := by
  decide +kernel
def t136909 : CertTree := (.dual 30 [(1,p 0x2a520e290610828f34518828c2),(2,p 0x15290710830d2c418820c2),(2,p 0x14840b1c318818c2),(1,p 0x2108)] [])
theorem t136909_ok : checkTreeNode 11 72 11 [6,1,0,0,2,9,4,0,5,3] [10] [] t136909 = true := by
  decide +kernel
def t136908 : CertTree := (.advance 3 5 t172186)
theorem t136908_ok : checkTreeNode 11 72 11 [6,1,0,9,2,0,4,10,5,3] [] [] t136908 = true := by
  dsimp only [t136908, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t172186_ok]
  decide +kernel
def t136907 : CertTree := (.advance 3 5 t172185)
theorem t136907_ok : checkTreeNode 11 72 11 [6,1,0,9,2,10,4,0,5,3] [] [] t136907 = true := by
  dsimp only [t136907, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t172185_ok]
  decide +kernel
def t136906 : CertTree := (.conflictDup 1 3 3 5)
theorem t136906_ok : checkTreeNode 11 72 11 [6,1,10,9,2,0,4,0,5,3] [] [] t136906 = true := by
  decide +kernel
def t136905 : CertTree := (.dual 30 [(1,p 0x2a520e548314398834518828c2),(2,p 0x2a520e44731431882c418820c2),(2,p 0x29081e318a1c318818c2),(1,p 0x318c)] [])
theorem t136905_ok : checkTreeNode 11 72 11 [6,1,0,9,2,0,4,0,5,3] [10] [] t136905 = true := by
  decide +kernel
def t136904 : CertTree := (.branch false t172181 [(3,t172182),(5,t172183),(7,t172184)])
theorem t136904_ok : checkTreeNode 11 72 11 [6,1,9,0,2,0,4,0,5,3] [] [] t136904 = true := by
  dsimp only [t136904, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t172181_ok,t172182_ok,t172183_ok,t172184_ok]
  decide +kernel
def t136903 : CertTree := (.conflictDup 4 7 7 10)
theorem t136903_ok : checkTreeNode 11 72 11 [6,1,0,0,2,10,4,5,8,3] [] [] t136903 = true := by
  decide +kernel
def t136902 : CertTree := (.advance 8 10 t172180)
theorem t136902_ok : checkTreeNode 11 72 11 [6,1,0,10,2,0,4,5,8,3] [] [] t136902 = true := by
  dsimp only [t136902, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t172180_ok]
  decide +kernel
def t136901 : CertTree := (.conflictDup 1 3 8 10)
theorem t136901_ok : checkTreeNode 11 72 11 [6,1,10,0,2,0,4,5,8,3] [] [] t136901 = true := by
  decide +kernel
def t136900 : CertTree := (.dual 30 [(1,p 0xa90628f34518828c2),(2,p 0x88e628d2c418820c2),(2,p 0x78c628b1c318818c2),(1,p 0x63182108)] [])
theorem t136900_ok : checkTreeNode 11 72 11 [6,1,0,0,2,0,4,5,8,3] [10] [] t136900 = true := by
  decide +kernel
def t136899 : CertTree := (.branch false t172176 [(3,t172177),(5,t172178),(7,t172179)])
theorem t136899_ok : checkTreeNode 11 72 11 [8,1,5,0,2,0,4,0,7,3] [] [] t136899 = true := by
  dsimp only [t136899, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t172176_ok,t172177_ok,t172178_ok,t172179_ok]
  decide +kernel
def t136898 : CertTree := (.dual 6 [(1,p 0x22418a2c520c2904)] [])
theorem t136898_ok : checkTreeNode 11 72 11 [7,1,5,0,2,0,4,10,9,3] [] [] t136898 = true := by
  decide +kernel
def t136897 : CertTree := (.conflictDup 4 6 8 10)
theorem t136897_ok : checkTreeNode 11 72 11 [7,1,5,0,2,10,4,0,9,3] [] [] t136897 = true := by
  decide +kernel
def t136896 : CertTree := (.conflictDup 3 5 8 10)
theorem t136896_ok : checkTreeNode 11 72 11 [7,1,5,10,2,0,4,0,9,3] [] [] t136896 = true := by
  decide +kernel
def t136895 : CertTree := (.dual 30 [(1,p 0x2a520e54831478c41852082902),(2,p 0x2a520e44731468a41842082102),(2,p 0x52103c63142908),(1,p 0x63182108)] [])
theorem t136895_ok : checkTreeNode 11 72 11 [7,1,5,0,2,0,4,0,9,3] [10] [] t136895 = true := by
  decide +kernel
def t136894 : CertTree := (.advance 3 5 t172175)
theorem t136894_ok : checkTreeNode 11 72 11 [5,1,0,9,2,0,4,8,7,3] [] [] t136894 = true := by
  dsimp only [t136894, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t172175_ok]
  decide +kernel
def t136893 : CertTree := (.branch false t172171 [(3,t172172),(5,t172173),(7,t172174)])
theorem t136893_ok : checkTreeNode 11 72 11 [5,1,8,0,2,0,4,0,7,3] [] [] t136893 = true := by
  dsimp only [t136893, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t172171_ok,t172172_ok,t172173_ok,t172174_ok]
  decide +kernel
def t136892 : CertTree := (.advance 6 8 t172170)
theorem t136892_ok : checkTreeNode 11 72 11 [5,1,0,8,2,0,4,7,9,3] [] [] t136892 = true := by
  dsimp only [t136892, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t172170_ok]
  decide +kernel
def t136891 : CertTree := (.advance 6 8 t172169)
theorem t136891_ok : checkTreeNode 11 72 11 [5,1,8,0,2,0,4,7,10,3] [] [] t136891 = true := by
  dsimp only [t136891, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t172169_ok]
  decide +kernel
def t136890 : CertTree := (.conflictDup 0 3 5 7)
theorem t136890_ok : checkTreeNode 11 72 11 [5,1,8,0,2,10,4,7,0,3] [] [] t136890 = true := by
  decide +kernel
def t136889 : CertTree := (.dual 30 [(1,p 0xa94940a49ca9062873103186),(2,p 0x54a4a0524e4473143188),(2,p 0x1529281e318a),(1,p 0xa4a4318c)] [])
theorem t136889_ok : checkTreeNode 11 72 11 [5,1,8,10,2,0,4,7,0,3] [] [] t136889 = true := by
  decide +kernel
def t136888 : CertTree := (.dual 30 [(1,p 0x54a4a0524e54831478c41852082902),(2,p 0x54a4a0524e44731468a41842082102),(2,p 0x2a52503c63142908),(1,p 0x1494863182108)] [])
theorem t136888_ok : checkTreeNode 11 72 11 [5,1,8,0,2,0,4,7,0,3] [10] [] t136888 = true := by
  decide +kernel
def t136887 : CertTree := (.advance 8 10 t172168)
theorem t136887_ok : checkTreeNode 11 72 11 [5,1,0,7,2,0,4,10,8,3] [] [] t136887 = true := by
  dsimp only [t136887, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t172168_ok]
  decide +kernel
def t136886 : CertTree := (.advance 8 10 t172167)
theorem t136886_ok : checkTreeNode 11 72 11 [5,1,0,7,2,10,4,0,8,3] [] [] t136886 = true := by
  dsimp only [t136886, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t172167_ok]
  decide +kernel
def t136885 : CertTree := (.conflictDup 1 3 8 10)
theorem t136885_ok : checkTreeNode 11 72 11 [5,1,10,7,2,0,4,0,8,3] [] [] t136885 = true := by
  decide +kernel
def t136884 : CertTree := (.dual 30 [(1,p 0x2a520e548314398834518828c2),(2,p 0x2a520e44731431882c418820c2),(2,p 0x29081e318a1c318818c2),(1,p 0x318c)] [])
theorem t136884_ok : checkTreeNode 11 72 11 [5,1,0,7,2,0,4,0,8,3] [10] [] t136884 = true := by
  decide +kernel
def t136883 : CertTree := (.branch false t172164 [(2,t172165),(5,t172166)])
theorem t136883_ok : checkTreeNode 11 72 11 [5,1,0,7,2,0,4,8,10,3] [] [] t136883 = true := by
  dsimp only [t136883, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t172164_ok,t172165_ok,t172166_ok]
  decide +kernel
def t136882 : CertTree := (.conflictDup 4 6 6 8)
theorem t136882_ok : checkTreeNode 11 72 11 [5,1,0,7,2,10,4,8,0,3] [] [] t136882 = true := by
  decide +kernel
def t136881 : CertTree := (.dual 30 [(1,p 0xa94940a49ca9062873103186),(2,p 0x54a4a0524e4473143188),(2,p 0x1529281e318a),(1,p 0xa4a4318c)] [])
theorem t136881_ok : checkTreeNode 11 72 11 [5,1,10,7,2,0,4,8,0,3] [] [] t136881 = true := by
  decide +kernel
def t136880 : CertTree := (.dual 30 [(1,p 0x54a4a0524e548314398834518828c2),(2,p 0x54a4a0524e44731431882c418820c2),(2,p 0x1529281e318a1c318818c2),(1,p 0xa4a4318c)] [])
theorem t136880_ok : checkTreeNode 11 72 11 [5,1,0,7,2,0,4,8,0,3] [10] [] t136880 = true := by
  decide +kernel
def t136879 : CertTree := (.branch false t172161 [(3,t172162),(5,t172163)])
theorem t136879_ok : checkTreeNode 11 72 11 [5,1,7,0,2,0,4,10,9,3] [] [] t136879 = true := by
  dsimp only [t136879, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t172161_ok,t172162_ok,t172163_ok]
  decide +kernel
def t136878 : CertTree := (.conflictDup 4 6 8 10)
theorem t136878_ok : checkTreeNode 11 72 11 [5,1,7,0,2,10,4,0,9,3] [] [] t136878 = true := by
  decide +kernel
def t136877 : CertTree := (.conflictDup 3 5 8 10)
theorem t136877_ok : checkTreeNode 11 72 11 [5,1,7,10,2,0,4,0,9,3] [] [] t136877 = true := by
  decide +kernel
def t136876 : CertTree := (.dual 30 [(1,p 0x2a520e54831478c41852082902),(2,p 0x2a520e44731468a41842082102),(2,p 0x52103c63142908),(1,p 0x63182108)] [])
theorem t136876_ok : checkTreeNode 11 72 11 [5,1,7,0,2,0,4,0,9,3] [10] [] t136876 = true := by
  decide +kernel
def t136875 : CertTree := (.conflictDup 5 7 7 9)
theorem t136875_ok : checkTreeNode 11 72 11 [7,1,0,0,2,4,10,5,9,3] [] [] t136875 = true := by
  decide +kernel
def t136874 : CertTree := (.conflictDup 3 5 8 10)
theorem t136874_ok : checkTreeNode 11 72 11 [7,1,0,10,2,4,0,5,9,3] [] [] t136874 = true := by
  decide +kernel
def t136873 : CertTree := (.advance 1 3 t172160)
theorem t136873_ok : checkTreeNode 11 72 11 [7,1,10,0,2,4,0,5,9,3] [] [] t136873 = true := by
  dsimp only [t136873, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t172160_ok]
  decide +kernel
def t136872 : CertTree := (.dual 30 [(1,p 0x1528e610728f34518828c2),(2,p 0x1520e60e728d2c418820c2),(2,p 0x78e730b1c318818c2),(1,p 0x739c2108)] [])
theorem t136872_ok : checkTreeNode 11 72 11 [7,1,0,0,2,4,0,5,9,3] [10] [] t136872 = true := by
  decide +kernel
def t97995 : CertTree := (.branch false t136913 [(2,t136914),(3,t136915),(5,t136916)])
theorem t97995_ok : checkTreeNode 11 72 10 [6,1,0,0,2,0,4,9,5,3] [] [] t97995 = true := by
  dsimp only [t97995, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t136913_ok,t136914_ok,t136915_ok,t136916_ok]
  decide +kernel
def t97994 : CertTree := (.branch false t136909 [(2,t136910),(3,t136911),(7,t136912)])
theorem t97994_ok : checkTreeNode 11 72 10 [6,1,0,0,2,9,4,0,5,3] [] [] t97994 = true := by
  dsimp only [t97994, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t136909_ok,t136910_ok,t136911_ok,t136912_ok]
  decide +kernel
def t97993 : CertTree := (.branch false t136905 [(2,t136906),(5,t136907),(7,t136908)])
theorem t97993_ok : checkTreeNode 11 72 10 [6,1,0,9,2,0,4,0,5,3] [] [] t97993 = true := by
  dsimp only [t97993, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t136905_ok,t136906_ok,t136907_ok,t136908_ok]
  decide +kernel
def t97992 : CertTree := (.advance 1 3 t136904)
theorem t97992_ok : checkTreeNode 11 72 10 [6,1,9,0,2,0,4,0,5,3] [] [] t97992 = true := by
  dsimp only [t97992, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t136904_ok]
  decide +kernel
def t97991 : CertTree := (.dual 30 [(1,p 0x54a41ca90628f34518828c2),(2,p 0x54a41c88e628d2c418820c2),(2,p 0xa42078c628b1c318818c2),(1,p 0x63182108)] [])
theorem t97991_ok : checkTreeNode 11 72 10 [6,1,0,0,2,0,4,0,5,3] [9] [] t97991 = true := by
  decide +kernel
def t97990 : CertTree := (.branch false t136900 [(2,t136901),(3,t136902),(5,t136903)])
theorem t97990_ok : checkTreeNode 11 72 10 [6,1,0,0,2,0,4,5,8,3] [] [] t97990 = true := by
  dsimp only [t97990, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t136900_ok,t136901_ok,t136902_ok,t136903_ok]
  decide +kernel
def t97989 : CertTree := (.advance 8 10 t136899)
theorem t97989_ok : checkTreeNode 11 72 10 [8,1,5,0,2,0,4,0,7,3] [] [] t97989 = true := by
  dsimp only [t97989, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t136899_ok]
  decide +kernel
def t97988 : CertTree := (.branch false t136895 [(3,t136896),(5,t136897),(7,t136898)])
theorem t97988_ok : checkTreeNode 11 72 10 [7,1,5,0,2,0,4,0,9,3] [] [] t97988 = true := by
  dsimp only [t97988, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t136895_ok,t136896_ok,t136897_ok,t136898_ok]
  decide +kernel
def t97987 : CertTree := (.conflictDup 0 3 6 8)
theorem t97987_ok : checkTreeNode 11 72 10 [7,1,5,0,2,0,4,9,0,3] [] [] t97987 = true := by
  decide +kernel
def t97986 : CertTree := (.conflictDup 0 3 5 7)
theorem t97986_ok : checkTreeNode 11 72 10 [7,1,5,0,2,9,4,0,0,3] [] [] t97986 = true := by
  decide +kernel
def t97985 : CertTree := (.dual 30 [(1,p 0x1554a41ca9062873103186),(2,p 0xaaa520e4473143188),(2,p 0x1529081e318a),(1,p 0xa4a4318c)] [])
theorem t97985_ok : checkTreeNode 11 72 10 [7,1,5,9,2,0,4,0,0,3] [] [] t97985 = true := by
  decide +kernel
def t97984 : CertTree := (.dual 30 [(1,p 0xaaa520e54831478c41852082902),(2,p 0xaaa520e44731468a41842082102),(2,p 0x2a52103c63142908),(1,p 0x1494863182108)] [])
theorem t97984_ok : checkTreeNode 11 72 10 [7,1,5,0,2,0,4,0,0,3] [9] [] t97984 = true := by
  decide +kernel
def t97983 : CertTree := (.conflictDup 4 7 7 9)
theorem t97983_ok : checkTreeNode 11 72 10 [5,1,0,0,2,9,4,8,7,3] [] [] t97983 = true := by
  decide +kernel
def t97982 : CertTree := (.advance 8 10 t136894)
theorem t97982_ok : checkTreeNode 11 72 10 [5,1,0,9,2,0,4,8,7,3] [] [] t97982 = true := by
  dsimp only [t97982, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t136894_ok]
  decide +kernel
def t97981 : CertTree := (.conflictDup 1 3 8 10)
theorem t97981_ok : checkTreeNode 11 72 10 [5,1,9,0,2,0,4,8,7,3] [] [] t97981 = true := by
  decide +kernel
def t97980 : CertTree := (.dual 30 [(1,p 0xa90628f34518828c2),(2,p 0x88e628d2c418820c2),(2,p 0x78c628b1c318818c2),(1,p 0x63182108)] [])
theorem t97980_ok : checkTreeNode 11 72 10 [5,1,0,0,2,0,4,8,7,3] [9] [] t97980 = true := by
  decide +kernel
def t97979 : CertTree := (.advance 8 10 t136893)
theorem t97979_ok : checkTreeNode 11 72 10 [5,1,8,0,2,0,4,0,7,3] [] [] t97979 = true := by
  dsimp only [t97979, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t136893_ok]
  decide +kernel
def t97978 : CertTree := (.advance 3 5 t136892)
theorem t97978_ok : checkTreeNode 11 72 10 [5,1,0,8,2,0,4,7,9,3] [] [] t97978 = true := by
  dsimp only [t97978, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t136892_ok]
  decide +kernel
def t97977 : CertTree := (.conflictDup 4 6 6 8)
theorem t97977_ok : checkTreeNode 11 72 10 [5,1,0,8,2,9,4,7,0,3] [] [] t97977 = true := by
  decide +kernel
def t97976 : CertTree := (.conflictDup 1 3 3 5)
theorem t97976_ok : checkTreeNode 11 72 10 [5,1,9,8,2,0,4,7,0,3] [] [] t97976 = true := by
  decide +kernel
def t97975 : CertTree := (.dual 30 [(1,p 0x54a4a0524e548314398834518828c2),(2,p 0x54a4a0524e44731431882c418820c2),(2,p 0x1529281e318a1c318818c2),(1,p 0xa4a4318c)] [])
theorem t97975_ok : checkTreeNode 11 72 10 [5,1,0,8,2,0,4,7,0,3] [9] [] t97975 = true := by
  decide +kernel
def t97974 : CertTree := (.branch false t136888 [(3,t136889),(5,t136890),(8,t136891)])
theorem t97974_ok : checkTreeNode 11 72 10 [5,1,8,0,2,0,4,7,0,3] [] [] t97974 = true := by
  dsimp only [t97974, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t136888_ok,t136889_ok,t136890_ok,t136891_ok]
  decide +kernel
def t97973 : CertTree := (.branch false t136884 [(2,t136885),(5,t136886),(7,t136887)])
theorem t97973_ok : checkTreeNode 11 72 10 [5,1,0,7,2,0,4,0,8,3] [] [] t97973 = true := by
  dsimp only [t97973, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t136884_ok,t136885_ok,t136886_ok,t136887_ok]
  decide +kernel
def t97972 : CertTree := (.branch false t136880 [(2,t136881),(5,t136882),(8,t136883)])
theorem t97972_ok : checkTreeNode 11 72 10 [5,1,0,7,2,0,4,8,0,3] [] [] t97972 = true := by
  dsimp only [t97972, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t136880_ok,t136881_ok,t136882_ok,t136883_ok]
  decide +kernel
def t97971 : CertTree := (.branch false t136876 [(3,t136877),(5,t136878),(7,t136879)])
theorem t97971_ok : checkTreeNode 11 72 10 [5,1,7,0,2,0,4,0,9,3] [] [] t97971 = true := by
  dsimp only [t97971, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t136876_ok,t136877_ok,t136878_ok,t136879_ok]
  decide +kernel
def t97970 : CertTree := (.conflictDup 0 3 6 8)
theorem t97970_ok : checkTreeNode 11 72 10 [5,1,7,0,2,0,4,9,0,3] [] [] t97970 = true := by
  decide +kernel
def t97969 : CertTree := (.conflictDup 0 3 5 7)
theorem t97969_ok : checkTreeNode 11 72 10 [5,1,7,0,2,9,4,0,0,3] [] [] t97969 = true := by
  decide +kernel
def t97968 : CertTree := (.dual 10001 [(833,p 0xaaa520e4473143988),(834,p 0xaaa4a0e3c73143188)] [])
theorem t97968_ok : checkTreeNode 11 72 10 [5,1,7,9,2,0,4,0,0,3] [] [] t97968 = true := by
  decide +kernel
def t97967 : CertTree := (.dual 30 [(1,p 0xaaa520e54831478c41852082902),(2,p 0xaaa520e44731468a41842082102),(2,p 0x2a52103c63142908),(1,p 0x1494863182108)] [])
theorem t97967_ok : checkTreeNode 11 72 10 [5,1,7,0,2,0,4,0,0,3] [9] [] t97967 = true := by
  decide +kernel
def t97966 : CertTree := (.branch false t136872 [(2,t136873),(3,t136874),(6,t136875)])
theorem t97966_ok : checkTreeNode 11 72 10 [7,1,0,0,2,4,0,5,9,3] [] [] t97966 = true := by
  dsimp only [t97966, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t136872_ok,t136873_ok,t136874_ok,t136875_ok]
  decide +kernel
def t97965 : CertTree := (.dual 30 [(1,p 0x2a5250292714930f34518828c2),(2,p 0x15292814938d2c418820c2),(2,p 0xa94940b1c318818c2),(1,p 0xa4a42108)] [])
theorem t97965_ok : checkTreeNode 11 72 10 [7,1,0,0,2,4,9,5,0,3] [] [] t97965 = true := by
  decide +kernel
def t97964 : CertTree := (.dual 9999 [(667,p 0x54a4a0a94730939441c834618830c2),(166,p 0x54a4a0990730839439c834618830c2)] [])
theorem t97964_ok : checkTreeNode 11 72 10 [7,1,0,9,2,4,0,5,0,3] [] [] t97964 = true := by
  decide +kernel
def t97963 : CertTree := (.dual 9997 [(714,p 0x54a4a0a94730a39488c41862083102),(2857,p 0x4a52)] [])
theorem t97963_ok : checkTreeNode 11 72 10 [7,1,9,0,2,4,0,5,0,3] [] [] t97963 = true := by
  decide +kernel
def t97962 : CertTree := (.dual 30 [(1,p 0xa94941528e610728f34518828c2),(2,p 0xa94941520e60e728d2c418820c2),(2,p 0x54a4a078e730b1c318818c2),(1,p 0x14948739c2108)] [])
theorem t97962_ok : checkTreeNode 11 72 10 [7,1,0,0,2,4,0,5,0,3] [9] [] t97962 = true := by
  decide +kernel
def t60123 : CertTree := (.branch false t97991 [(2,t97992),(3,t97993),(5,t97994),(7,t97995)])
theorem t60123_ok : checkTreeNode 11 72 9 [6,1,0,0,2,0,4,0,5,3] [] [] t60123 = true := by
  dsimp only [t60123, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t97991_ok,t97992_ok,t97993_ok,t97994_ok,t97995_ok]
  decide +kernel
def t60122 : CertTree := (.advance 6 8 t97990)
theorem t60122_ok : checkTreeNode 11 72 9 [6,1,0,0,2,0,4,5,8,3] [] [] t60122 = true := by
  dsimp only [t60122, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t97990_ok]
  decide +kernel
def t60121 : CertTree := (.dual 30 [(1,p 0x2a5250292714930f34518828c2),(2,p 0x15292814938d2c418820c2),(2,p 0xa94940b1c318818c2),(1,p 0xa4a42108)] [])
theorem t60121_ok : checkTreeNode 11 72 9 [6,1,0,0,2,8,4,5,0,3] [] [] t60121 = true := by
  decide +kernel
def t60120 : CertTree := (.dual 10000 [(278,p 0x54a4a0524e54931441882c518828c2),(833,p 0x54a4a0524e44831439882c518828c2),(2500,p 0x4a52)] [])
theorem t60120_ok : checkTreeNode 11 72 9 [6,1,0,8,2,0,4,5,0,3] [] [] t60120 = true := by
  decide +kernel
def t60119 : CertTree := (.conflictDup 1 3 6 8)
theorem t60119_ok : checkTreeNode 11 72 9 [6,1,8,0,2,0,4,5,0,3] [] [] t60119 = true := by
  decide +kernel
def t60118 : CertTree := (.dual 30 [(1,p 0xa94940a49ca90628f34518828c2),(2,p 0xa94940a49c88e628d2c418820c2),(2,p 0x54a4a078c628b1c318818c2),(1,p 0x1494863182108)] [])
theorem t60118_ok : checkTreeNode 11 72 9 [6,1,0,0,2,0,4,5,0,3] [8] [] t60118 = true := by
  decide +kernel
def t60117 : CertTree := (.dual 10001 [(667,p 0x890628d14830a410b),(666,p 0x78e628b14830a4107),(1334,p 0x68c6287),(666,p 0x3)] [])
theorem t60117_ok : checkTreeNode 11 72 9 [0,1,5,0,2,0,4,8,7,3] [] [] t60117 = true := by
  decide +kernel
def t60116 : CertTree := (.conflictDup 4 6 8 10)
theorem t60116_ok : checkTreeNode 11 72 9 [0,1,5,0,2,8,4,0,7,3] [] [] t60116 = true := by
  decide +kernel
def t60115 : CertTree := (.conflictDup 3 5 8 10)
theorem t60115_ok : checkTreeNode 11 72 9 [0,1,5,8,2,0,4,0,7,3] [] [] t60115 = true := by
  decide +kernel
def t60114 : CertTree := (.advance 0 2 t97989)
theorem t60114_ok : checkTreeNode 11 72 9 [8,1,5,0,2,0,4,0,7,3] [] [] t60114 = true := by
  dsimp only [t60114, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t97989_ok]
  decide +kernel
def t60113 : CertTree := (.dual 30 [(1,p 0x54a41ca90628f18830a410b),(2,p 0x54a41c88e628d1483084109),(2,p 0x14840f18c50a4207),(1,p 0x18c6084205),(9,p 0x3)] [])
theorem t60113_ok : checkTreeNode 11 72 9 [0,1,5,0,2,0,4,0,7,3] [8] [] t60113 = true := by
  decide +kernel
def t60112 : CertTree := (.branch false t97984 [(3,t97985),(5,t97986),(7,t97987),(8,t97988)])
theorem t60112_ok : checkTreeNode 11 72 9 [7,1,5,0,2,0,4,0,0,3] [] [] t60112 = true := by
  dsimp only [t60112, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t97984_ok,t97985_ok,t97986_ok,t97987_ok,t97988_ok]
  decide +kernel
def t60111 : CertTree := (.branch false t97980 [(2,t97981),(3,t97982),(5,t97983)])
theorem t60111_ok : checkTreeNode 11 72 9 [5,1,0,0,2,0,4,8,7,3] [] [] t60111 = true := by
  dsimp only [t60111, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t97980_ok,t97981_ok,t97982_ok,t97983_ok]
  decide +kernel
def t60110 : CertTree := (.conflictDup 4 6 8 10)
theorem t60110_ok : checkTreeNode 11 72 9 [5,1,0,0,2,8,4,0,7,3] [] [] t60110 = true := by
  decide +kernel
def t60109 : CertTree := (.conflictDup 3 5 8 10)
theorem t60109_ok : checkTreeNode 11 72 9 [5,1,0,8,2,0,4,0,7,3] [] [] t60109 = true := by
  decide +kernel
def t60108 : CertTree := (.advance 1 3 t97979)
theorem t60108_ok : checkTreeNode 11 72 9 [5,1,8,0,2,0,4,0,7,3] [] [] t60108 = true := by
  dsimp only [t60108, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t97979_ok]
  decide +kernel
def t60107 : CertTree := (.dual 30 [(1,p 0x54a41ca90628f34518828c2),(2,p 0x54a41c88e628d2c418820c2),(2,p 0xa42078c628b1c318818c2),(1,p 0x63182108)] [])
theorem t60107_ok : checkTreeNode 11 72 9 [5,1,0,0,2,0,4,0,7,3] [8] [] t60107 = true := by
  decide +kernel
def t60106 : CertTree := (.conflictDup 6 8 8 10)
theorem t60106_ok : checkTreeNode 11 72 9 [5,1,0,0,2,0,4,7,8,3] [] [] t60106 = true := by
  decide +kernel
def t60105 : CertTree := (.dual 10002 [(741,p 0x54a4a0524e252612928f2c518828c2),(370,p 0x15292812938d1c318818c2),(741,p 0xa92940b1c318818c2)] [])
theorem t60105_ok : checkTreeNode 11 72 9 [5,1,0,0,2,8,4,7,0,3] [] [] t60105 = true := by
  decide +kernel
def t60104 : CertTree := (.branch false t97975 [(2,t97976),(5,t97977),(8,t97978)])
theorem t60104_ok : checkTreeNode 11 72 9 [5,1,0,8,2,0,4,7,0,3] [] [] t60104 = true := by
  dsimp only [t60104, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t97975_ok,t97976_ok,t97977_ok,t97978_ok]
  decide +kernel
def t60103 : CertTree := (.advance 1 3 t97974)
theorem t60103_ok : checkTreeNode 11 72 9 [5,1,8,0,2,0,4,7,0,3] [] [] t60103 = true := by
  dsimp only [t60103, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t97974_ok]
  decide +kernel
def t60102 : CertTree := (.dual 30 [(1,p 0xa94940a49ca90628f34518828c2),(2,p 0xa94940a49c88e628d2c418820c2),(2,p 0x54a4a078c628b1c318818c2),(1,p 0x1494863182108)] [])
theorem t60102_ok : checkTreeNode 11 72 9 [5,1,0,0,2,0,4,7,0,3] [8] [] t60102 = true := by
  decide +kernel
def t60101 : CertTree := (.advance 3 5 t97973)
theorem t60101_ok : checkTreeNode 11 72 9 [5,1,0,7,2,0,4,0,8,3] [] [] t60101 = true := by
  dsimp only [t60101, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t97973_ok]
  decide +kernel
def t60100 : CertTree := (.advance 3 5 t97972)
theorem t60100_ok : checkTreeNode 11 72 9 [5,1,0,7,2,0,4,8,0,3] [] [] t60100 = true := by
  dsimp only [t60100, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t97972_ok]
  decide +kernel
def t60099 : CertTree := (.dual 9997 [(714,p 0x555290714830a41442083c718830c2),(715,p 0x264210),(2142,p 0x4a52)] [])
theorem t60099_ok : checkTreeNode 11 72 9 [5,1,0,7,2,8,4,0,0,3] [] [] t60099 = true := by
  decide +kernel
def t60098 : CertTree := (.conflictDup 1 3 3 5)
theorem t60098_ok : checkTreeNode 11 72 9 [5,1,8,7,2,0,4,0,0,3] [] [] t60098 = true := by
  decide +kernel
def t60097 : CertTree := (.dual 30 [(1,p 0xaaa520e548314398834518828c2),(2,p 0xaaa520e44731431882c418820c2),(2,p 0x1529081e318a1c318818c2),(1,p 0xa4a4318c)] [])
theorem t60097_ok : checkTreeNode 11 72 9 [5,1,0,7,2,0,4,0,0,3] [8] [] t60097 = true := by
  decide +kernel
def t60096 : CertTree := (.branch false t97967 [(3,t97968),(5,t97969),(7,t97970),(8,t97971)])
theorem t60096_ok : checkTreeNode 11 72 9 [5,1,7,0,2,0,4,0,0,3] [] [] t60096 = true := by
  dsimp only [t60096, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t97967_ok,t97968_ok,t97969_ok,t97970_ok,t97971_ok]
  decide +kernel
def t60095 : CertTree := (.branch false t97962 [(2,t97963),(3,t97964),(6,t97965),(8,t97966)])
theorem t60095_ok : checkTreeNode 11 72 9 [7,1,0,0,2,4,0,5,0,3] [] [] t60095 = true := by
  dsimp only [t60095, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t97962_ok,t97963_ok,t97964_ok,t97965_ok,t97966_ok]
  decide +kernel
def t30629 : CertTree := (.advance 8 10 t60123)
theorem t30629_ok : checkTreeNode 11 72 8 [6,1,0,0,2,0,4,0,5,3] [] [] t30629 = true := by
  dsimp only [t30629, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t60123_ok]
  decide +kernel
def t30628 : CertTree := (.branch false t60118 [(2,t60119),(3,t60120),(5,t60121),(8,t60122)])
theorem t30628_ok : checkTreeNode 11 72 8 [6,1,0,0,2,0,4,5,0,3] [] [] t30628 = true := by
  dsimp only [t30628, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t60118_ok,t60119_ok,t60120_ok,t60121_ok,t60122_ok]
  decide +kernel
def t30627 : CertTree := (.branch false t60113 [(0,t60114),(3,t60115),(5,t60116),(7,t60117)])
theorem t30627_ok : checkTreeNode 11 72 8 [0,1,5,0,2,0,4,0,7,3] [] [] t30627 = true := by
  dsimp only [t30627, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t60113_ok,t60114_ok,t60115_ok,t60116_ok,t60117_ok]
  decide +kernel
def t30626 : CertTree := (.dual 10001 [(667,p 0xa94940a49c890628d14830a410b),(666,p 0xa94940949c78e628b14830a4107),(1334,p 0xa4a468c6287),(666,p 0x3)] [])
theorem t30626_ok : checkTreeNode 11 72 8 [0,1,5,0,2,0,4,7,0,3] [] [] t30626 = true := by
  decide +kernel
def t30625 : CertTree := (.dual 10001 [(667,p 0xaaa520e210610828d14830a410b),(666,p 0x2aa92838b14830a4107),(1334,p 0xa908407),(666,p 0x3)] [])
theorem t30625_ok : checkTreeNode 11 72 8 [0,1,5,0,2,7,4,0,0,3] [] [] t30625 = true := by
  decide +kernel
def t30624 : CertTree := (.dual 30 [(1,p 0x55529072a418a1cc40c618b),(2,p 0x2aa9483911cc50c6209),(2,p 0x54a42078c6287),(1,p 0x29290c6305),(9,p 0x3)] [])
theorem t30624_ok : checkTreeNode 11 72 8 [0,1,5,7,2,0,4,0,0,3] [] [] t30624 = true := by
  decide +kernel
def t30623 : CertTree := (.advance 0 2 t60112)
theorem t30623_ok : checkTreeNode 11 72 8 [7,1,5,0,2,0,4,0,0,3] [] [] t30623 = true := by
  dsimp only [t30623, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t60112_ok]
  decide +kernel
def t30622 : CertTree := (.dual 30 [(1,p 0x1554a41ca90628f18830a410b),(2,p 0x1554a41c88e628d1483084109),(2,p 0xa94840f18c50a4207),(1,p 0x525218c6084205),(9,p 0x3)] [])
theorem t30622_ok : checkTreeNode 11 72 8 [0,1,5,0,2,0,4,0,0,3] [7] [] t30622 = true := by
  decide +kernel
def t30621 : CertTree := (.branch false t60107 [(2,t60108),(3,t60109),(5,t60110),(7,t60111)])
theorem t30621_ok : checkTreeNode 11 72 8 [5,1,0,0,2,0,4,0,7,3] [] [] t30621 = true := by
  dsimp only [t30621, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t60107_ok,t60108_ok,t60109_ok,t60110_ok,t60111_ok]
  decide +kernel
def t30620 : CertTree := (.branch false t60102 [(2,t60103),(3,t60104),(5,t60105),(8,t60106)])
theorem t30620_ok : checkTreeNode 11 72 8 [5,1,0,0,2,0,4,7,0,3] [] [] t30620 = true := by
  dsimp only [t30620, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t60102_ok,t60103_ok,t60104_ok,t60105_ok,t60106_ok]
  decide +kernel
def t30619 : CertTree := (.dual 2 [(1,p 0x1544841c58e18c4)] [])
theorem t30619_ok : checkTreeNode 11 72 8 [5,1,0,0,2,7,4,0,0,3] [] [] t30619 = true := by
  decide +kernel
def t30618 : CertTree := (.branch false t60097 [(2,t60098),(5,t60099),(7,t60100),(8,t60101)])
theorem t30618_ok : checkTreeNode 11 72 8 [5,1,0,7,2,0,4,0,0,3] [] [] t30618 = true := by
  dsimp only [t30618, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t60097_ok,t60098_ok,t60099_ok,t60100_ok,t60101_ok]
  decide +kernel
def t30617 : CertTree := (.advance 1 3 t60096)
theorem t30617_ok : checkTreeNode 11 72 8 [5,1,7,0,2,0,4,0,0,3] [] [] t30617 = true := by
  dsimp only [t30617, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t60096_ok]
  decide +kernel
def t30616 : CertTree := (.dual 30 [(1,p 0x1554a41ca90628f34518828c2),(2,p 0x1554a41c88e628d2c418820c2),(2,p 0x54a42078c628b1c318818c2),(1,p 0x1494863182108)] [])
theorem t30616_ok : checkTreeNode 11 72 8 [5,1,0,0,2,0,4,0,0,3] [7] [] t30616 = true := by
  decide +kernel
def t30615 : CertTree := (.dual 10004 [(667,p 0x2a51cc28e51e68c3109),(1333,p 0x1ce7163863105),(333,p 0x3863105)] [])
theorem t30615_ok : checkTreeNode 11 72 8 [0,1,0,0,2,4,0,7,5,3] [] [] t30615 = true := by
  decide +kernel
def t30614 : CertTree := (.dual 9999 [(571,p 0x54a41c520c29051e68c310d),(858,p 0x29081a3863107),(285,p 0x84203863105),(286,p 0x108405),(2857,p 0x3)] [])
theorem t30614_ok : checkTreeNode 11 72 8 [0,1,0,0,2,4,7,0,5,3] [] [] t30614 = true := by
  decide +kernel
def t30613 : CertTree := (.dual 9999 [(571,p 0x55528e614728739068c310d),(858,p 0x2a78e73073943863107),(285,p 0x84203863105),(286,p 0x108405),(2857,p 0x3)] [])
theorem t30613_ok : checkTreeNode 11 72 8 [0,1,0,7,2,4,0,0,5,3] [] [] t30613 = true := by
  decide +kernel
def t30612 : CertTree := (.conflictDup 1 3 8 10)
theorem t30612_ok : checkTreeNode 11 72 8 [0,1,7,0,2,4,0,0,5,3] [] [] t30612 = true := by
  decide +kernel
def t30611 : CertTree := (.conflictDup 0 2 8 10)
theorem t30611_ok : checkTreeNode 11 72 8 [7,1,0,0,2,4,0,0,5,3] [] [] t30611 = true := by
  decide +kernel
def t30610 : CertTree := (.dual 30 [(1,p 0xaaa51cc20e51e68a310b),(2,p 0xaaa41cc1ce51a5883109),(2,p 0x54f1ce6163863107),(1,p 0x1ce7084205),(9,p 0x3)] [])
theorem t30610_ok : checkTreeNode 11 72 8 [0,1,0,0,2,4,0,0,5,3] [7] [] t30610 = true := by
  decide +kernel
def t30609 : CertTree := (.dual 10004 [(667,p 0x2a51cc28e51e68c3109),(1333,p 0x1ce7163863105),(333,p 0x3863105)] [])
theorem t30609_ok : checkTreeNode 11 72 8 [0,1,0,0,2,4,0,5,7,3] [] [] t30609 = true := by
  decide +kernel
def t30608 : CertTree := (.dual 30 [(1,p 0x54a4a0524e29261e68a310b),(2,p 0x2a525029271a5883109),(2,p 0x152928163863107),(1,p 0x2929084205),(9,p 0x3)] [])
theorem t30608_ok : checkTreeNode 11 72 8 [0,1,0,0,2,4,7,5,0,3] [] [] t30608 = true := by
  decide +kernel
def t30607 : CertTree := (.dual 9999 [(571,p 0xa94941528e614728739068c310d),(858,p 0x54a4a078e73073943863107),(285,p 0xa4a43863105),(286,p 0x129485),(2857,p 0x3)] [])
theorem t30607_ok : checkTreeNode 11 72 8 [0,1,0,7,2,4,0,5,0,3] [] [] t30607 = true := by
  decide +kernel
def t30606 : CertTree := (.dual 10000 [(714,p 0xa94941528e614728f1c830c410d),(715,p 0xa929407),(3571,p 0x3)] [])
theorem t30606_ok : checkTreeNode 11 72 8 [0,1,7,0,2,4,0,5,0,3] [] [] t30606 = true := by
  decide +kernel
def t30605 : CertTree := (.advance 0 2 t60095)
theorem t30605_ok : checkTreeNode 11 72 8 [7,1,0,0,2,4,0,5,0,3] [] [] t30605 = true := by
  dsimp only [t30605, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t60095_ok]
  decide +kernel
def t30604 : CertTree := (.dual 30 [(1,p 0x1529282a51cc20e51e68a310b),(2,p 0x1529282a41cc1ce51a5883109),(2,p 0xa94940f1ce6163863107),(1,p 0x52521ce7084205),(9,p 0x3)] [])
theorem t30604_ok : checkTreeNode 11 72 8 [0,1,0,0,2,4,0,5,0,3] [7] [] t30604 = true := by
  decide +kernel
def t12694 : CertTree := (.dual 3 [(1,p 0xf18c5163863107)] [])
theorem t12694_ok : checkTreeNode 11 72 7 [0,1,0,0,2,0,4,6,5,3] [] [] t12694 = true := by
  decide +kernel
def t12693 : CertTree := (.conflictDup 4 6 8 10)
theorem t12693_ok : checkTreeNode 11 72 7 [0,1,0,0,2,6,4,0,5,3] [] [] t12693 = true := by
  decide +kernel
def t12692 : CertTree := (.conflictDup 3 5 8 10)
theorem t12692_ok : checkTreeNode 11 72 7 [0,1,0,6,2,0,4,0,5,3] [] [] t12692 = true := by
  decide +kernel
def t12691 : CertTree := (.dual 10001 [(86,p 0x54a41ca94628f1c830e410b),(173,p 0x54a41c88e628b14830a4107),(1293,p 0x54a41c78e628b14830a4107),(2586,p 0xc6305)] [])
theorem t12691_ok : checkTreeNode 11 72 7 [0,1,6,0,2,0,4,0,5,3] [] [] t12691 = true := by
  decide +kernel
def t12690 : CertTree := (.advance 0 2 t30629)
theorem t12690_ok : checkTreeNode 11 72 7 [6,1,0,0,2,0,4,0,5,3] [] [] t12690 = true := by
  dsimp only [t12690, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t30629_ok]
  decide +kernel
def t12689 : CertTree := (.dual 30 [(1,p 0xa94839520c51e68a310b),(2,p 0xa9483911cc51a5883109),(2,p 0x14840f18c5163863107),(1,p 0x18c6084205),(9,p 0x3)] [])
theorem t12689_ok : checkTreeNode 11 72 7 [0,1,0,0,2,0,4,0,5,3] [6] [] t12689 = true := by
  decide +kernel
def t12688 : CertTree := (.conflictDup 6 8 8 10)
theorem t12688_ok : checkTreeNode 11 72 7 [0,1,0,0,2,0,4,5,6,3] [] [] t12688 = true := by
  decide +kernel
def t12687 : CertTree := (.dual 30 [(1,p 0x54a4a0524e29261e68a310b),(2,p 0x2a525029271a5883109),(2,p 0x152928163863107),(1,p 0x2929084205),(9,p 0x3)] [])
theorem t12687_ok : checkTreeNode 11 72 7 [0,1,0,0,2,6,4,5,0,3] [] [] t12687 = true := by
  decide +kernel
def t12686 : CertTree := (.dual 10002 [(370,p 0xa94940a49c990628831068c310d),(618,p 0xa94940a49c88e628731058a310b),(61,p 0xa92940d18c50c6205),(247,p 0x1525280c6305),(432,p 0x29290c6305),(309,p 0x149485),(1296,p 0x129485)] [])
theorem t12686_ok : checkTreeNode 11 72 7 [0,1,0,6,2,0,4,5,0,3] [] [] t12686 = true := by
  decide +kernel
def t12685 : CertTree := (.dual 10002 [(1667,p 0xa94940a49c890628b14830a4107),(5000,p 0x3)] [])
theorem t12685_ok : checkTreeNode 11 72 7 [0,1,6,0,2,0,4,5,0,3] [] [] t12685 = true := by
  decide +kernel
def t12684 : CertTree := (.advance 0 2 t30628)
theorem t12684_ok : checkTreeNode 11 72 7 [6,1,0,0,2,0,4,5,0,3] [] [] t12684 = true := by
  dsimp only [t12684, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t30628_ok]
  decide +kernel
def t12683 : CertTree := (.dual 30 [(1,p 0x15292814939520c51e68a310b),(2,p 0x1529281493911cc51a5883109),(2,p 0xa94940f18c5163863107),(1,p 0x525218c6084205),(9,p 0x3)] [])
theorem t12683_ok : checkTreeNode 11 72 7 [0,1,0,0,2,0,4,5,0,3] [6] [] t12683 = true := by
  decide +kernel
def t12682 : CertTree := (.branch false t30622 [(0,t30623),(3,t30624),(5,t30625),(7,t30626),(8,t30627)])
theorem t12682_ok : checkTreeNode 11 72 7 [0,1,5,0,2,0,4,0,0,3] [] [] t12682 = true := by
  dsimp only [t12682, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t30622_ok,t30623_ok,t30624_ok,t30625_ok,t30626_ok,t30627_ok]
  decide +kernel
def t12681 : CertTree := (.branch false t30616 [(2,t30617),(3,t30618),(5,t30619),(7,t30620),(8,t30621)])
theorem t12681_ok : checkTreeNode 11 72 7 [5,1,0,0,2,0,4,0,0,3] [] [] t12681 = true := by
  dsimp only [t12681, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t30616_ok,t30617_ok,t30618_ok,t30619_ok,t30620_ok,t30621_ok]
  decide +kernel
def t12680 : CertTree := (.branch false t30610 [(0,t30611),(2,t30612),(3,t30613),(6,t30614),(7,t30615)])
theorem t12680_ok : checkTreeNode 11 72 7 [0,1,0,0,2,4,0,0,5,3] [] [] t12680 = true := by
  dsimp only [t12680, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t30610_ok,t30611_ok,t30612_ok,t30613_ok,t30614_ok,t30615_ok]
  decide +kernel
def t12679 : CertTree := (.branch false t30604 [(0,t30605),(2,t30606),(3,t30607),(6,t30608),(8,t30609)])
theorem t12679_ok : checkTreeNode 11 72 7 [0,1,0,0,2,4,0,5,0,3] [] [] t12679 = true := by
  dsimp only [t12679, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t30604_ok,t30605_ok,t30606_ok,t30607_ok,t30608_ok,t30609_ok]
  decide +kernel
def t4015 : CertTree := (.branch false t12689 [(0,t12690),(2,t12691),(3,t12692),(5,t12693),(7,t12694)])
theorem t4015_ok : checkTreeNode 11 72 6 [0,1,0,0,2,0,4,0,5,3] [] [] t4015 = true := by
  dsimp only [t4015, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t12689_ok,t12690_ok,t12691_ok,t12692_ok,t12693_ok,t12694_ok]
  decide +kernel
def t4014 : CertTree := (.branch false t12683 [(0,t12684),(2,t12685),(3,t12686),(5,t12687),(8,t12688)])
theorem t4014_ok : checkTreeNode 11 72 6 [0,1,0,0,2,0,4,5,0,3] [] [] t4014 = true := by
  dsimp only [t4014, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t12683_ok,t12684_ok,t12685_ok,t12686_ok,t12687_ok,t12688_ok]
  decide +kernel
def t4013 : CertTree := (.dual 9998 [(431,p 0x1554a41c520c29052278e310d),(86,p 0x1554a41c520c29051e58a3107),(1681,p 0x5512107123863105),(733,p 0x2929084205)] [])
theorem t4013_ok : checkTreeNode 11 72 6 [0,1,0,0,2,5,4,0,0,3] [] [] t4013 = true := by
  decide +kernel
def t4012 : CertTree := (.dual 10000 [(1111,p 0x1554a41c890628831058a310b),(1667,p 0x149485)] [])
theorem t4012_ok : checkTreeNode 11 72 6 [0,1,0,5,2,0,4,0,0,3] [] [] t4012 = true := by
  decide +kernel
def t4011 : CertTree := (.advance 1 3 t12682)
theorem t4011_ok : checkTreeNode 11 72 6 [0,1,5,0,2,0,4,0,0,3] [] [] t4011 = true := by
  dsimp only [t4011, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t12682_ok]
  decide +kernel
def t4010 : CertTree := (.advance 0 2 t12681)
theorem t4010_ok : checkTreeNode 11 72 6 [5,1,0,0,2,0,4,0,0,3] [] [] t4010 = true := by
  dsimp only [t4010, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t12681_ok]
  decide +kernel
def t4009 : CertTree := (.dual 30 [(1,p 0x2aa94839520c51e68a310b),(2,p 0x2aa9483911cc51a5883109),(2,p 0xa94840f18c5163863107),(1,p 0x525218c6084205),(9,p 0x3)] [])
theorem t4009_ok : checkTreeNode 11 72 6 [0,1,0,0,2,0,4,0,0,3] [5] [] t4009 = true := by
  decide +kernel
def t4008 : CertTree := (.advance 4 6 t12680)
theorem t4008_ok : checkTreeNode 11 72 6 [0,1,0,0,2,4,0,0,5,3] [] [] t4008 = true := by
  dsimp only [t4008, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t12680_ok]
  decide +kernel
def t4007 : CertTree := (.advance 4 6 t12679)
theorem t4007_ok : checkTreeNode 11 72 6 [0,1,0,0,2,4,0,5,0,3] [] [] t4007 = true := by
  dsimp only [t4007, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t12679_ok]
  decide +kernel
def t4006 : CertTree := (.dual 9999 [(571,p 0x1554a41c520c29051e68c310d),(858,p 0x1529081a3863107),(285,p 0x5484203863105),(286,p 0x9908405),(2857,p 0x3)] [])
theorem t4006_ok : checkTreeNode 11 72 6 [0,1,0,0,2,4,5,0,0,3] [] [] t4006 = true := by
  decide +kernel
def t4005 : CertTree := (.dual 9999 [(909,p 0x1555520e610728739068c310b),(1818,p 0x2a88e7385),(909,p 0x9908405)] [])
theorem t4005_ok : checkTreeNode 11 72 6 [0,1,0,5,2,4,0,0,0,3] [] [] t4005 = true := by
  decide +kernel
def t4004 : CertTree := (.conflictDup 1 3 4 6)
theorem t4004_ok : checkTreeNode 11 72 6 [0,1,5,0,2,4,0,0,0,3] [] [] t4004 = true := by
  decide +kernel
def t4003 : CertTree := (.conflictDup 0 2 4 6)
theorem t4003_ok : checkTreeNode 11 72 6 [5,1,0,0,2,4,0,0,0,3] [] [] t4003 = true := by
  decide +kernel
def t4002 : CertTree := (.dual 30 [(1,p 0x2aaaa51cc20e51e68a310b),(2,p 0x2aaaa41cc1ce51a5883109),(2,p 0x1554f1ce6163863107),(1,p 0x52521ce7084205),(9,p 0x3)] [])
theorem t4002_ok : checkTreeNode 11 72 6 [0,1,0,0,2,4,0,0,0,3] [5] [] t4002 = true := by
  decide +kernel
def t927 : CertTree := (.branch false t4009 [(0,t4010),(2,t4011),(3,t4012),(5,t4013),(7,t4014),(8,t4015)])
theorem t927_ok : checkTreeNode 11 72 5 [0,1,0,0,2,0,4,0,0,3] [] [] t927 = true := by
  dsimp only [t927, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t4009_ok,t4010_ok,t4011_ok,t4012_ok,t4013_ok,t4014_ok,t4015_ok]
  decide +kernel
def t926 : CertTree := (.branch false t4002 [(0,t4003),(2,t4004),(3,t4005),(6,t4006),(7,t4007),(8,t4008)])
theorem t926_ok : checkTreeNode 11 72 5 [0,1,0,0,2,4,0,0,0,3] [] [] t926 = true := by
  dsimp only [t926, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t4002_ok,t4003_ok,t4004_ok,t4005_ok,t4006_ok,t4007_ok,t4008_ok]
  decide +kernel
end Pure11L72
